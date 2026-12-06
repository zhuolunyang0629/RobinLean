module

public import PaperFormalization.Internal.Section5UHS3Global
public import PaperFormalization.Internal.Section5GapScales
public import PaperFormalization.Internal.Section3FirstEstimateData
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Coeff
public import PaperFormalization.Internal.WeakGradientCompSmooth
public import PaperFormalization.Internal.WeakGradientBasic
public import PaperFormalization.Frozen.Section3GapSet
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Module.Connected
public import PaperFormalization.Frozen.Section3Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.Cauchy
public import PaperFormalization.Internal.Section3RobinC1Tests
public import PaperFormalization.Internal.Section5UHGapPaths
public import PaperFormalization.Internal.Section5UHHarmonicMax
public import PaperFormalization.Internal.Section3AffineGeometry
public import Mathlib.Topology.ExtendFrom
public import PaperFormalization.Internal.Section5AffineBridgeGreen
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Internal.GapDomainData
public import PaperFormalization.Internal.Section4FibreMeasure
public import PaperFormalization.Internal.Section5UHLocalTrace
public import PaperFormalization.Internal.Section3FaceIntegralC1
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PaperFormalization.Internal.Section5UHGapPathIncrement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Set
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.DefEqTransformations

/-! Section 5 (Lemma 5.5), vertical derivative bound: the gap is connected, and GT 8.11 (premise) gives a smooth representative of a
weakly harmonic `H¹` function on it. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

/-- The gap domain over a ball is connected. -/
theorem section5_vd_gap_isConnected {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hR : 0 < R)
    (hh : ∀ i, ContinuousOn (h i) (Metric.ball 0 R))
    (hlt : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      -ε / 2 + h 1 t < ε / 2 + h 0 t) :
    IsConnected (section3GapSet Set.univ a Q ε R h 0 R) := by
  set Φ : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → EuclideanSpace ℝ (Fin n) := fun p =>
    a + Q.symm (WithLp.toLp 2 (p.1, (-ε / 2 + h 1 p.1) +
      p.2 * ((ε / 2 + h 0 p.1) - (-ε / 2 + h 1 p.1)))) with hΦ
  have hS : IsConnected (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R ×ˢ Set.Ioo (0 : ℝ) 1) :=
    (Metric.isConnected_ball hR).prod (isConnected_Ioo zero_lt_one)
  have hcont : ContinuousOn Φ (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R ×ˢ Set.Ioo (0 : ℝ) 1) := by
    have h0 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ => h 0 p.1)
        (Metric.ball 0 R ×ˢ Set.Ioo (0 : ℝ) 1) :=
      (hh 0).comp continuous_fst.continuousOn (fun p hp => hp.1)
    have h1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ => h 1 p.1)
        (Metric.ball 0 R ×ˢ Set.Ioo (0 : ℝ) 1) :=
      (hh 1).comp continuous_fst.continuousOn (fun p hp => hp.1)
    have hz : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ =>
        (-ε / 2 + h 1 p.1) + p.2 * ((ε / 2 + h 0 p.1) - (-ε / 2 + h 1 p.1)))
        (Metric.ball 0 R ×ˢ Set.Ioo (0 : ℝ) 1) :=
      (continuousOn_const.add h1).add (continuous_snd.continuousOn.mul
        ((continuousOn_const.add h0).sub (continuousOn_const.add h1)))
    have hpair : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ =>
        WithLp.toLp 2 (p.1, (-ε / 2 + h 1 p.1) +
          p.2 * ((ε / 2 + h 0 p.1) - (-ε / 2 + h 1 p.1))))
        (Metric.ball 0 R ×ˢ Set.Ioo (0 : ℝ) 1) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.continuous.comp_continuousOn
        (continuous_fst.continuousOn.prodMk hz)
    exact continuousOn_const.add (Q.symm.continuous.comp_continuousOn hpair)
  have himage : Φ '' (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R ×ˢ Set.Ioo (0 : ℝ) 1) =
      section3GapSet Set.univ a Q ε R h 0 R := by
    ext x
    constructor
    · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      have htR : ‖t‖ < R := mem_ball_zero_iff.mp ht
      have hl := hlt t ht
      have hQ : Q (Φ (t, s) - a) = WithLp.toLp 2 (t, (-ε / 2 + h 1 t) +
          s * ((ε / 2 + h 0 t) - (-ε / 2 + h 1 t))) := by
        simp only [hΦ, add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply]
      refine ⟨trivial, ?_, ?_, ?_, ?_⟩
      · rw [hQ]; exact htR
      · rw [hQ]; simp only [WithLp.toLp_fst, WithLp.toLp_snd]; nlinarith [hs.1, hs.2]
      · rw [hQ]; simp only [WithLp.toLp_fst, WithLp.toLp_snd]; nlinarith [hs.1, hs.2]
      · rw [hQ]; simpa using htR
    · rintro ⟨-, h1, h2, h3, -⟩
      set t := (Q (x - a)).fst
      set z := (Q (x - a)).snd
      have ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := mem_ball_zero_iff.mpr h1
      have hl := hlt t ht
      have hd : 0 < (ε / 2 + h 0 t) - (-ε / 2 + h 1 t) := by linarith
      refine ⟨(t, (z - (-ε / 2 + h 1 t)) / ((ε / 2 + h 0 t) - (-ε / 2 + h 1 t))),
        ⟨ht, ?_, ?_⟩, ?_⟩
      · exact div_pos (by linarith) hd
      · rw [div_lt_one hd]; linarith
      · simp only [hΦ]
        rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel]
        have : WithLp.toLp 2 (t, z) = Q (x - a) := rfl
        rw [this, LinearIsometryEquiv.symm_apply_apply]
        abel
  rw [← himage]
  exact hS.image Φ hcont

/-- GT 8.11 applied to the Laplacian on a bounded connected open set. -/
theorem section5_vd_gt811_laplace (hGT811 : section5_a01_gt811_smooth_statement) {n : ℕ} (hn : 2 ≤ n)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hWb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hWc : IsConnected (W : Set (EuclideanSpace ℝ (Fin n))))
    (u : ↥(Sobolev.h1_subspace W))
    (hweak : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (W : Set (EuclideanSpace ℝ (Fin n))) →
      ∫ x, fderiv ℝ ψ x (u.val.snd x) ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))) = 0) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ v (W : Set (EuclideanSpace ℝ (Fin n))) ∧
      v =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] u.val.fst := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hne : (W : Set (EuclideanSpace ℝ (Fin n))) ≠ Set.univ := fun h =>
    NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin n)) (h ▸ hWb)
  have hfin : IsFiniteMeasure (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hWb.measure_lt_top⟩
  have hsnd : Integrable (fun x => u.val.snd x) (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp u.val.snd).integrable one_le_two
  have hflux : ∀ i : Fin n, ∀ x : EuclideanSpace ℝ (Fin n),
      (∑ j : Fin n, (fun (i j : Fin n) (_ : EuclideanSpace ℝ (Fin n)) => if i = j then (1 : ℝ) else 0)
        i j x * u.val.snd x j + (fun _ _ => (0 : ℝ)) i x * u.val.fst x) = u.val.snd x i := by
    intro i x
    simp [ite_mul, Finset.sum_ite_eq]
  have hlow : ∀ x : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin n, (fun _ _ => (0 : ℝ)) i x * u.val.snd x i +
        (fun _ => (0 : ℝ)) x * u.val.fst x) = 0 := by
    intro x; simp
  refine hGT811 n hn W hne hWc 1 n 0 one_pos (Nat.cast_nonneg n) le_rfl
    (fun i j _ => if i = j then (1 : ℝ) else 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0)
    (fun _ => 0)
    (fun _ _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const)
    (fun _ => aestronglyMeasurable_const) aestronglyMeasurable_const
    (fun _ _ => contDiffOn_const) (fun _ => contDiffOn_const) (fun _ => contDiffOn_const)
    contDiffOn_const contDiffOn_const ?_ ?_ ?_ u (integrableOn_zero.locallyIntegrableOn) ?_ ?_ ?_
  · intro x _ ξ
    have hξ : ‖ξ‖ ^ 2 = ∑ i : Fin n, ξ i * ξ i := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    linarith
  · intro x _
    have h1 : ∀ i j : Fin n, |(if i = j then (1 : ℝ) else 0)| ^ 2 = if i = j then 1 else 0 := by
      intro i j; split_ifs <;> simp
    simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  · intro x _
    simp
  · intro i
    refine IntegrableOn.locallyIntegrableOn (s := (W : Set (EuclideanSpace ℝ (Fin n)))) ?_
    have hi : Integrable (fun x => u.val.snd x i) (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).integrable_comp hsnd
    exact hi.congr (ae_of_all _ fun x => (hflux i x).symm)
  · exact LocallyIntegrableOn.congr (ae_of_all _ fun x => (hlow x).symm)
      (integrableOn_zero).locallyIntegrableOn
  · intro ψ hψ hc hs
    have hexp : ∀ x, (∑ i : Fin n, (∑ j : Fin n,
        (fun (i j : Fin n) (_ : EuclideanSpace ℝ (Fin n)) => if i = j then (1 : ℝ) else 0) i j x *
          u.val.snd x j + (fun _ _ => (0 : ℝ)) i x * u.val.fst x) *
          (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)) -
        (∑ i : Fin n, (fun _ _ => (0 : ℝ)) i x * u.val.snd x i + (fun _ => (0 : ℝ)) x * u.val.fst x) *
          ψ x) = fderiv ℝ ψ x (u.val.snd x) := by
      intro x
      rw [hlow x, zero_mul, sub_zero, section5_a01_gt811_fderiv_coord_expand (fderiv ℝ ψ x) (u.val.snd x)]
      exact Finset.sum_congr rfl fun i _ => by rw [hflux i x]
    obtain ⟨C, hC⟩ := hc.fderiv (𝕜 := ℝ) |>.exists_bound_of_continuous (hψ.continuous_fderiv one_ne_zero)
    have hint : Integrable (fun x => fderiv ℝ ψ x (u.val.snd x))
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) := by
      refine (hsnd.norm.const_mul C).mono' ?_ (ae_of_all _ fun x => ?_)
      · exact (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
          (hψ.continuous_fderiv one_ne_zero).aestronglyMeasurable hsnd.aestronglyMeasurable
      · exact ((fderiv ℝ ψ x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
    refine ⟨hint.congr (ae_of_all _ fun x => (hexp x).symm), by simp, ?_⟩
    calc _ = ∫ x, fderiv ℝ ψ x (u.val.snd x) ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))) :=
          integral_congr_ae (ae_of_all _ hexp)
      _ = 0 := hweak ψ hψ hc hs
      _ = _ := by simp

end PaperFormalization.Internal
