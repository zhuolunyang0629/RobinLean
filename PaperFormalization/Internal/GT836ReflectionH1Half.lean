module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperFormalization.Internal.GT836ReflectionTests
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import PaperFormalization.Internal.WeakGradientBasic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Tactic.NormNum

/-! # GT 8.36 flat-boundary reflection: H1Half -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff BigOperators

namespace PaperFormalization.Internal

/-- Integration by parts for a pair of reflected tests. The cutoff error
vanishes because the normal part of the pair is antisymmetric. -/
theorem gt836Reflection_halfball_test {n : ℕ} (j : Fin n) (r : ℝ)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hW : (W : Set _) = {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j})
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw : Sobolev.has_weak_gradient_on W u D)
    (hu : MemLp u 2 (volume.restrict (W : Set _)))
    (hD : MemLp D 2 (volume.restrict (W : Set _)))
    (v : EuclideanSpace ℝ (Fin n))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ Metric.ball 0 r) :
    (∫ x in W,
      (ψ x * inner ℝ v (D x) + ψ (gt836ReflectionIsometry j x) *
        inner ℝ (gt836ReflectionIsometry j v) (D x)) +
      (fderiv ℝ ψ x v +
        fderiv ℝ ψ (gt836ReflectionIsometry j x) v) * u x) = 0 := by
  let μ := volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [hW]
    exact ne_of_lt ((measure_mono (show {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j} ⊆ Metric.ball 0 r from fun _ hx => hx.1)).trans_lt measure_ball_lt_top))
  let R := gt836ReflectionIsometry j
  let ψR := fun x => ψ (R x)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hψR : ContDiff ℝ ∞ ψR := hψ.comp R.contDiff
  have hcψR : HasCompactSupport ψR := hcψ.comp_homeomorph R.toHomeomorph
  have hsψR : tsupport ψR ⊆ Metric.ball 0 r := by
    intro x hx
    exact (gt836ReflectionIsometry_mem_ball j r x).mp
      (hsψ ((tsupport_comp_subset_preimage ψ R.continuous) hx))
  have hψRder (x : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ ψR x (R v) = fderiv ℝ ψ (R x) v := by
    rw [gt836Reflection_fderiv_comp_direction j hψ1,
      gt836ReflectionIsometry_involution]
  let K := fun x =>
    (ψ x * inner ℝ v (D x) + ψR x * inner ℝ (R v) (D x)) +
      (fderiv ℝ ψ x v + fderiv ℝ ψR x (R v)) * u x
  have hui : Integrable u μ := hu.integrable one_le_two
  have hDi : Integrable D μ := hD.integrable one_le_two
  have htψ : MemLp ψ ∞ μ := hψ.continuous.memLp_top_of_hasCompactSupport hcψ μ
  have htψR : MemLp ψR ∞ μ := hψR.continuous.memLp_top_of_hasCompactSupport hcψR μ
  have htDψ := gt836Reflection_test_direction_memLp v hψ1 hcψ μ
  have htDψR := gt836Reflection_test_direction_memLp (R v)
    (hψR.of_le (by simp)) hcψR μ
  have hK : Integrable K μ :=
    (((hDi.const_inner v).mul_of_top_right htψ).add
      ((hDi.const_inner (R v)).mul_of_top_right htψR)).add
        (hui.mul_of_top_right (htDψ.add htDψR))
  obtain ⟨C, hC, hb⟩ := gt836Reflection_transition_deriv_bound
  obtain ⟨L, hL⟩ := gt836Reflection_test_lipschitz hψ1 hcψ
  let M : ℝ := 4 * C * (L : ℝ) * |v j|
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let E := fun m x =>
    gt836ReflectionCutoffSlope j m x * v j * (ψ x - ψR x) * u x
  let H := fun m x => gt836ReflectionCutoff j m x * K x + E m x
  have hmem : ∀ᵐ x ∂μ, x ∈ W := ae_restrict_mem W.isOpen.measurableSet
  have hpos : ∀ᵐ x ∂μ, 0 < x j := by
    filter_upwards [hmem] with x hx
    change x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) at hx
    rw [hW] at hx
    exact hx.2
  have hzero (m : ℕ) : ∫ x, H m x ∂μ = 0 := by
    let φ := gt836ReflectionCutoffTest j r W hW m ψ hψ hcψ hsψ
    let φR := gt836ReflectionCutoffTest j r W hW m ψR hψR hcψR hsψR
    have hh := gt836Reflection_weak_test hw v φ
    have hhR := gt836Reflection_weak_test hw (R v) φR
    have hsum : (∫ x in W,
        (φ x * inner ℝ v (D x) + fderiv ℝ φ x v * u x) +
        (φR x * inner ℝ (R v) (D x) + fderiv ℝ φR x (R v) * u x)) = 0 := by
      rw [integral_add hh.1 hhR.1, hh.2, hhR.2, add_zero]
    convert hsum using 1
    congr 1
    funext x
    have hdφ : fderiv ℝ φ x v =
        gt836ReflectionCutoffSlope j m x * v j * ψ x +
        gt836ReflectionCutoff j m x * fderiv ℝ ψ x v := by
      change fderiv ℝ (fun y => gt836ReflectionCutoff j m y * ψ y) x v = _
      rw [fderiv_fun_mul ((gt836ReflectionCutoff_contDiff j m).differentiable (by simp) x)
        (hψ.differentiable (by simp) x)]
      simp only [add_apply, smul_apply,
        gt836ReflectionCutoff_fderiv, smul_eq_mul]
      ring
    have hdφR : fderiv ℝ φR x (R v) =
        gt836ReflectionCutoffSlope j m x * (-v j) * ψR x +
        gt836ReflectionCutoff j m x * fderiv ℝ ψR x (R v) := by
      change fderiv ℝ (fun y => gt836ReflectionCutoff j m y * ψR y) x (R v) = _
      rw [fderiv_fun_mul ((gt836ReflectionCutoff_contDiff j m).differentiable (by simp) x)
        (hψR.differentiable (by simp) x)]
      simp only [add_apply, smul_apply,
        gt836ReflectionCutoff_fderiv, smul_eq_mul,
        R, gt836ReflectionIsometry_apply, ite_true]
      ring
    have hvφ : φ x = gt836ReflectionCutoff j m x * ψ x := rfl
    have hvφR : φR x = gt836ReflectionCutoff j m x * ψR x := rfl
    rw [hdφ, hdφR, hvφ, hvφR]
    dsimp only [H, E, K]
    ring
  have hHm (m : ℕ) : AEStronglyMeasurable (H m) μ := by
    have hα : Continuous (gt836ReflectionCutoffSlope j m) := by
      have hc : Continuous (deriv Real.smoothTransition) :=
        (contDiff_one_iff_deriv.mp (Real.smoothTransition.contDiff : ContDiff ℝ 1 _)).2
      exact (hc.comp (by fun_prop)).mul_const _
    exact ((gt836ReflectionCutoff_contDiff j m).continuous.aestronglyMeasurable.mul
      hK.aestronglyMeasurable).add
        (((hα.mul_const (v j)).mul (hψ.continuous.sub hψR.continuous)).aestronglyMeasurable.mul
          hu.aestronglyMeasurable)
  have hdom : Integrable (fun x => ‖K x‖ + M * ‖u x‖) μ :=
    hK.norm.add (hui.norm.const_mul M)
  have hbound (m : ℕ) : ∀ᵐ x ∂μ, ‖H m x‖ ≤ ‖K x‖ + M * ‖u x‖ := by
    filter_upwards [hpos] with x hx
    have hχ := gt836ReflectionCutoff_range j m x
    have hE : ‖E m x‖ ≤ M * ‖u x‖ := by
      have hb' := gt836ReflectionCutoffSlope_bound j C hC hb hL m hx
      dsimp only [E, M, ψR]
      calc
        _ = ‖gt836ReflectionCutoffSlope j m x * (ψ x - ψ (R x))‖ *
            |v j| * ‖u x‖ := by simp only [norm_mul, Real.norm_eq_abs]; ring
        _ ≤ (4 * C * (L : ℝ)) * |v j| * ‖u x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb' (abs_nonneg _))
            (norm_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hχ.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hχ.2) hE)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun m => H m x) atTop (𝓝 (K x)) := by
    filter_upwards [hpos] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [gt836ReflectionCutoff_eventually_one j hx] with m hm
    simp only [H, E, hm.1, hm.2, zero_mul, one_mul, add_zero]
  have ht := tendsto_integral_of_dominated_convergence (fun x => ‖K x‖ + M * ‖u x‖)
    hHm hdom hbound hlim
  have hKzero : ∫ x, K x ∂μ = 0 :=
    tendsto_nhds_unique ht (by simpa only [hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  simpa only [K, ψR, hψRder] using hKzero

end PaperFormalization.Internal
