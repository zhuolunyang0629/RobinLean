module

public import PaperFormalization.Internal.TracePositivePartBasic
public import PaperFormalization.Frozen.LipschitzBoundary
import PaperFormalization.Internal.H1SmoothDensity
import PaperFormalization.Internal.SmoothH1
import PaperFormalization.Internal.WeakGradientBasic
import PaperFormalization.Internal.WeakGradientPositivePartChain
import PaperFormalization.Internal.L2CompContDiff
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Continuous traces commute with C¹ compositions fixing zero

Smooth density, the classical chain rule, and closedness of the weak-gradient
graph construct the composed H¹ element and identify its trace.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization.Sobolev
open scoped Topology ENNReal

namespace PaperFormalization.Internal

/-- A bounded-derivative C¹ composition fixing zero has an H¹ realization, and
any continuous operator agreeing with C¹ test functions commutes with it. -/
theorem trace_positive_part_exists_comp
    {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hl : PaperFormalization.Geometry.has_lipschitz_boundary Ω)
    {σ : Measure (EuclideanSpace ℝ (Fin d))}
    (T : h1_subspace Ω →L[ℝ] Lp ℝ 2 σ)
    (hT : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      ∀ w : h1_subspace Ω, (w.val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] f →
        (T w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[σ] f)
    (u : h1_subspace Ω) {G : ℝ → ℝ}
    (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0) (hD : ∀ t, ‖deriv G t‖ ≤ 1) :
    ∃ w : h1_subspace Ω,
      (w.val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] (fun x => G (u.val.fst x)) ∧
      (w.val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict Ω]
        (fun x => deriv G (u.val.fst x) • u.val.snd x) ∧
      (T w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[σ] (fun x => G (T u x)) := by
  classical
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
  have hLip : LipschitzWith 1 G := lipschitzWith_of_nnnorm_deriv_le hG.differentiable_one
    (fun t => by exact_mod_cast hD t)
  have hDtop {μ : Measure (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
      (hf : MemLp f 2 μ) : MemLp (fun x => deriv G (f x)) ⊤ μ :=
    memLp_top_of_bound (hG.continuous_deriv_one.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      1 (Eventually.of_forall (fun x => hD (f x)))
  apply (exists_denseRange_linearMap_testFunction_h1_subspace hb hl).elim
  intro e he
  apply (mem_closure_iff_seq_limit.mp (he.2.2 u)).elim
  intro U hU
  have hUmem := hU.1
  have hUlim := hU.2
  choose φ hφ using hUmem
  have hs : Tendsto (fun k => (U k).val.fst) atTop (𝓝 u.val.fst) :=
    ((WithLp.continuous_fst 2 _ _).tendsto u.val).comp ((continuous_subtype_val.tendsto u).comp hUlim)
  have hg : Tendsto (fun k => (U k).val.snd) atTop (𝓝 u.val.snd) :=
    ((WithLp.continuous_snd 2 _ _).tendsto u.val).comp ((continuous_subtype_val.tendsto u).comp hUlim)
  have hUs (k : ℕ) : ((U k).val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] φ k := by
    rw [← hφ k]
    exact (he.1 (φ k)).1
  have hUg (k : ℕ) : ((U k).val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[μ] gradient (φ k) := by
    rw [← hφ k]
    exact (he.1 (φ k)).2
  have hφs (k : ℕ) : MemLp (φ k) 2 μ := (memLp_congr_ae (hUs k)).mp (Lp.memLp (U k).val.fst)
  have hφg (k : ℕ) : MemLp (gradient (φ k)) 2 μ := (memLp_congr_ae (hUg k)).mp (Lp.memLp (U k).val.snd)
  have hlims := tendsto_l2_comp_contDiff_one hφs hφg (Lp.memLp u.val.fst) (Lp.memLp u.val.snd)
    ((trace_positive_part_tendsto_lp hUs EventuallyEq.rfl).mp hs)
    ((trace_positive_part_tendsto_lp hUg EventuallyEq.rfl).mp hg) hG hD
  let F k x := G (φ k x)
  let H k x := deriv G (φ k x) • gradient (φ k) x
  let f x := G (u.val.fst x)
  let g x := deriv G (u.val.fst x) • u.val.snd x
  have hF (k : ℕ) : MemLp (F k) 2 μ := hLip.comp_memLp hG0 (hφs k)
  have hH (k : ℕ) : MemLp (H k) 2 μ := (hDtop (hφs k)).smul (hφg k)
  have hf : MemLp f 2 μ := hLip.comp_memLp hG0 (Lp.memLp u.val.fst)
  have hgg : MemLp g 2 μ := (hDtop (Lp.memLp u.val.fst)).smul (Lp.memLp u.val.snd)
  have hclass (k : ℕ) : has_weak_gradient_on Ω (F k) (H k) := by
    have hfk : ContDiff ℝ 1 (φ k : EuclideanSpace ℝ (Fin d) → ℝ) :=
      (φ k).contDiff.of_le (by simp)
    have heq : gradient (G ∘ φ k) = H k := by
      funext x
      apply ext_inner_right ℝ
      intro v
      rw [inner_gradient_left, real_inner_smul_left, inner_gradient_left]
      have hd := (hG.differentiable_one (φ k x)).hasDerivAt.comp_hasFDerivAt x
        (hfk.differentiable_one x).hasFDerivAt
      exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => L v) hd.fderiv
    have hc := has_weak_gradient_on_gradient_of_contDiff Ω (hG.comp hfk)
    rw [heq] at hc
    exact hc
  have hfg : has_weak_gradient_on Ω f g :=
    has_weak_gradient_on_of_tendsto_l2_pair hF hH hf hgg hclass hlims.1 hlims.2
  let W (k : ℕ) : h1_subspace Ω :=
    ⟨WithLp.toLp 2 ((hF k).toLp (F k), (hH k).toLp (H k)),
      (has_weak_gradient_on_congr_ae (hF k).coeFn_toLp (hH k).coeFn_toLp).mpr (hclass k)⟩
  let w : h1_subspace Ω := ⟨WithLp.toLp 2 (hf.toLp f, hgg.toLp g),
    (has_weak_gradient_on_congr_ae hf.coeFn_toLp hgg.coeFn_toLp).mpr hfg⟩
  have hWs (k : ℕ) : ((W k).val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] F k :=
    (hF k).coeFn_toLp
  have hWg (k : ℕ) : ((W k).val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[μ] H k :=
    (hH k).coeFn_toLp
  have hWlim : Tendsto W atTop (𝓝 w) := trace_positive_part_tendsto_h1
    ((trace_positive_part_tendsto_lp hWs hf.coeFn_toLp).mpr hlims.1)
    ((trace_positive_part_tendsto_lp hWg hgg.coeFn_toLp).mpr hlims.2)
  have hTU (k : ℕ) : (T (U k) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[σ] φ k :=
    hT (φ k) ((φ k).contDiff.of_le (by simp)) (φ k).hasCompactSupport (U k) (hUs k)
  have hTW (k : ℕ) : (T (W k) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[σ] F k :=
    hT (F k) (hG.comp ((φ k).contDiff.of_le (by simp)))
      ((φ k).hasCompactSupport.comp_left hG0) (W k) (hWs k)
  have hbφ (k : ℕ) : MemLp (φ k) 2 σ := (memLp_congr_ae (hTU k)).mp (Lp.memLp (T (U k)))
  have hbf : MemLp (fun x => G (T u x)) 2 σ := hLip.comp_memLp hG0 (Lp.memLp (T u))
  have hbscalar : Tendsto (fun k =>
      (eLpNorm (fun x => G (φ k x) - G (T u x)) 2 σ).toReal) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _
      ((trace_positive_part_tendsto_lp hTU EventuallyEq.rfl).mp ((T.continuous.tendsto u).comp hUlim))
    intro k
    apply ENNReal.toReal_mono ((hbφ k).sub (Lp.memLp (T u))).eLpNorm_ne_top
    apply eLpNorm_mono_ae (((hLip.comp_memLp hG0 (hbφ k)).sub hbf).aestronglyMeasurable)
    exact Eventually.of_forall (fun x => by simpa using hLip.norm_sub_le (φ k x) (T u x))
  have hb_lim : Tendsto (fun k => T (W k)) atTop (𝓝 (hbf.toLp (fun x => G (T u x)))) :=
    (trace_positive_part_tendsto_lp hTW hbf.coeFn_toLp).mpr hbscalar
  have heq := tendsto_nhds_unique ((T.continuous.tendsto w).comp hWlim) hb_lim
  refine ⟨w, hf.coeFn_toLp, hgg.coeFn_toLp, ?_⟩
  rw [heq]
  exact hbf.coeFn_toLp



end PaperFormalization.Internal

end
