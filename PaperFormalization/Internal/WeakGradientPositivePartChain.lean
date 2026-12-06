module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import PaperFormalization.Internal.H1GraphClosed
import PaperFormalization.Internal.WeakGradientBasic
import PaperFormalization.Internal.H1SmoothSequence
import PaperFormalization.Internal.L2DominatedConvergence
import PaperFormalization.Internal.SmoothH1
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A bounded C¹ chain rule for whole-space weak gradients

Closedness of the literal L² weak-gradient graph passes smooth approximation
identities to the limit. An almost everywhere convergent subsequence and an
L² majorant handle the continuous scalar derivative.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization.Sobolev
open scoped Topology

namespace PaperFormalization.Internal

/-- Strong L² convergence of both components preserves the weak-gradient relation. -/
theorem has_weak_gradient_on_of_tendsto_l2_pair
    {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ n, MemLp (f n) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : ∀ n, MemLp (g n) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : MemLp u 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hw : MemLp w 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hfg : ∀ n, has_weak_gradient_on Ω (f n) (g n))
    (hfu : Tendsto (fun n => (eLpNorm (f n - u) 2 (volume.restrict Ω)).toReal)
      atTop (𝓝 0))
    (hgw : Tendsto (fun n => (eLpNorm (g n - w) 2 (volume.restrict Ω)).toReal)
      atTop (𝓝 0)) : has_weak_gradient_on Ω u w := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
  let F n := (hf n).toLp (f n)
  let G n := (hg n).toLp (g n)
  let U := hu.toLp u
  let W := hw.toLp w
  have hF : Tendsto F atTop (𝓝 U) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf u hu).mpr
      ((ENNReal.tendsto_toReal_zero_iff (fun n => ((hf n).sub hu).eLpNorm_ne_top)).mp hfu)
  have hG : Tendsto G atTop (𝓝 W) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg w hw).mpr
      ((ENNReal.tendsto_toReal_zero_iff (fun n => ((hg n).sub hw).eLpNorm_ne_top)).mp hgw)
  have hp := (WithLp.prod_continuous_toLp 2 (Lp ℝ 2 μ)
    (Lp (EuclideanSpace ℝ (Fin d)) 2 μ)).tendsto (U, W)
    |>.comp (hF.prodMk_nhds hG)
  have hmem : ∀ᶠ n in atTop, WithLp.toLp 2 (F n, G n) ∈
      {p : WithLp 2 (Lp ℝ 2 μ × Lp (EuclideanSpace ℝ (Fin d)) 2 μ) |
        has_weak_gradient_on Ω p.fst p.snd} := by
    apply Eventually.of_forall
    intro n
    exact (has_weak_gradient_on_congr_ae (hf n).coeFn_toLp (hg n).coeFn_toLp).mpr (hfg n)
  have hUW := (isClosed_l2_weak_gradient_graph Ω).mem_of_tendsto hp hmem
  exact (has_weak_gradient_on_congr_ae hu.coeFn_toLp hw.coeFn_toLp).mp hUW

/-- A C¹ scalar map fixing zero with derivative bounded by one obeys the
whole-space weak-gradient chain rule. -/
theorem has_weak_gradient_on_univ_comp_contDiff
    {d : ℕ}
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2 volume)
    (hug : has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) u g)
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0)
    (hD : ∀ t, ‖deriv G t‖ ≤ 1) :
    has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (fun x => G (u x)) (fun x => deriv G (u x) • g x) := by
  have hDc : Continuous (deriv G) := (contDiff_one_iff_deriv.mp hG).2
  have hLip : LipschitzWith 1 G :=
    lipschitzWith_of_nnnorm_deriv_le hG.differentiable_one
      (fun t => by exact_mod_cast hD t)
  have hDtop {f : EuclideanSpace ℝ (Fin d) → ℝ}
      (hf : AEStronglyMeasurable f volume) :
      MemLp (fun x => deriv G (f x)) ⊤ volume :=
    memLp_top_of_bound (hDc.comp_aestronglyMeasurable hf) 1
      (Eventually.of_forall (fun x => hD (f x)))
  obtain ⟨F, hF, hFu, hFg⟩ := exists_contDiff_sequence_tendsto_l2_pair u g hug
  have hFin : TendstoInMeasure volume F atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0)
      ((ENNReal.tendsto_toReal_zero_iff
        (fun n => ((hF n).2.1.sub (Lp.memLp u)).eLpNorm_ne_top)).mp hFu)
  obtain ⟨s, hs, hsae⟩ := hFin.exists_seq_tendsto_ae
  let f n := F (s n)
  have hf (n : ℕ) : MemLp (f n) 2 volume := (hF (s n)).2.1
  have hgrad (n : ℕ) : MemLp (gradient (f n)) 2 volume := (hF (s n)).2.2.1
  let A n x := deriv G (f n x) • (gradient (f n) x - g x)
  let B n x := (deriv G (f n x) - deriv G (u x)) • g x
  have hAn (n : ℕ) : MemLp (A n) 2 volume :=
    (hDtop (hf n).aestronglyMeasurable).smul ((hgrad n).sub (Lp.memLp g))
  have hBn (n : ℕ) : MemLp (B n) 2 volume :=
    ((hDtop (hf n).aestronglyMeasurable).sub
      (hDtop (Lp.memLp u).aestronglyMeasurable)).smul (Lp.memLp g)
  have hAle (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
      ‖A n x‖ ≤ ‖gradient (f n) x - g x‖ := by
    dsimp only [A]
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)).trans_eq (one_mul _)
  have hAt : Tendsto (fun n => (eLpNorm (A n) 2 volume).toReal) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => ENNReal.toReal_nonneg) _ (hFg.comp hs.tendsto_atTop)
    intro n
    exact ENNReal.toReal_mono ((hgrad n).sub (Lp.memLp g)).eLpNorm_ne_top
      (eLpNorm_mono_ae (hAn n).aestronglyMeasurable (Eventually.of_forall (hAle n)))
  have hBbound (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ‖B n x‖ ≤ 2 * ‖g x‖ := by
    dsimp only [B]
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith only [hD (f n x), hD (u x)])
  have hBt : Tendsto (fun n => (eLpNorm (B n) 2 volume).toReal) atTop (𝓝 0) := by
    apply tendsto_eLpNorm_toReal_zero_of_dominated
      (fun n => (hBn n).aestronglyMeasurable) ((Lp.memLp g).norm.const_mul 2)
      (fun n => Eventually.of_forall (hBbound n))
    filter_upwards [hsae] with x hx
    have ht := ((hDc.tendsto (u x)).comp hx).sub_const (deriv G (u x))
    simpa only [B, f, Function.comp_def, sub_self, zero_smul] using ht.smul_const (g x)
  have hscalar (n : ℕ) : MemLp (fun x => G (f n x)) 2 volume :=
    hLip.comp_memLp hG0 (hf n)
  have hscalarU : MemLp (fun x => G (u x)) 2 volume :=
    hLip.comp_memLp hG0 (Lp.memLp u)
  have hvector (n : ℕ) : MemLp (fun x => deriv G (f n x) • gradient (f n) x) 2 volume :=
    (hDtop (hf n).aestronglyMeasurable).smul (hgrad n)
  have hvectorG : MemLp (fun x => deriv G (u x) • g x) 2 volume :=
    (hDtop (Lp.memLp u).aestronglyMeasurable).smul (Lp.memLp g)
  have hscalarT : Tendsto (fun n =>
      (eLpNorm (fun x => G (f n x) - G (u x)) 2 volume).toReal) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => ENNReal.toReal_nonneg) _ (hFu.comp hs.tendsto_atTop)
    intro n
    apply ENNReal.toReal_mono ((hf n).sub (Lp.memLp u)).eLpNorm_ne_top
    apply eLpNorm_mono_ae ((hscalar n).sub hscalarU).aestronglyMeasurable
    exact Eventually.of_forall (fun x => by simpa using hLip.norm_sub_le (f n x) (u x))
  have hvectorT : Tendsto (fun n =>
      (eLpNorm (fun x => deriv G (f n x) • gradient (f n) x -
        deriv G (u x) • g x) 2 volume).toReal) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => ENNReal.toReal_nonneg) _ (by simpa using hAt.add hBt)
    intro n
    have heq : (fun x => deriv G (f n x) • gradient (f n) x - deriv G (u x) • g x) =
        A n + B n := by
      funext x
      simp only [A, B, Pi.add_apply, smul_sub, sub_smul]
      abel
    rw [heq]
    exact lpNorm_add_le (hAn n) one_le_two
  have hclass (n : ℕ) : has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (fun x => G (f n x)) (fun x => deriv G (f n x) • gradient (f n) x) := by
    have hfn : ContDiff ℝ 1 (f n) := (hF (s n)).1.of_le (by simp)
    have heq : gradient (G ∘ f n) = fun x => deriv G (f n x) • gradient (f n) x := by
      funext x
      apply ext_inner_right ℝ
      intro v
      rw [inner_gradient_left, real_inner_smul_left, inner_gradient_left]
      have hd := (hG.differentiable_one (f n x)).hasDerivAt.comp_hasFDerivAt x
        (hfn.differentiable_one x).hasFDerivAt
      exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => L v) hd.fderiv
    have hc := has_weak_gradient_on_gradient_of_contDiff ⊤ (hG.comp hfn)
    rw [heq] at hc
    simpa only [Function.comp_def] using hc
  apply has_weak_gradient_on_of_tendsto_l2_pair
    (fun n => (hscalar n).restrict _) (fun n => (hvector n).restrict _)
    (hscalarU.restrict _) (hvectorG.restrict _) hclass
  · simpa only [Pi.sub_def, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hscalarT
  · simpa only [Pi.sub_def, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hvectorT
end PaperFormalization.Internal

end
