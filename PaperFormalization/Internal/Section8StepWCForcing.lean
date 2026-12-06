module

public import PaperFormalization.Internal.Section8StepWCPointwise
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Section 8 STEPW-C (variable `Γ`): the first-order forcing term

The face coefficients are `C¹` with `Λ`-bounded derivative on the ball, so
`ex(t) = Γ₀(t)⁻¹ − Γ₀(0)⁻¹ + Γ₁(t)⁻¹ − Γ₁(0)⁻¹` is bounded by `2 (|Λ|/γ₀²) ‖t‖`, and `ex · b` is
integrable for `b ∈ L²`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

theorem section8_swc_ex_bound {d : ℕ} (R γ₀ Λ : ℝ) (hR : 0 < R) (hγ₀ : 0 < γ₀)
    (Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (hlow : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, γ₀ ≤ Γ i t)
    (hC1 : ∀ i, ContDiffOn ℝ 1 (Γ i) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))
    (hder : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ (Γ i) t‖ ≤ Λ) :
    ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      |(Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹| ≤ 2 * (|Λ| / γ₀ ^ 2) * ‖t‖ := by
  intro t ht
  have a0 := section8_swc_inv_lip R γ₀ Λ hR hγ₀ (Γ 0) (hlow 0) (hC1 0) (hder 0) t ht
  have a1 := section8_swc_inv_lip R γ₀ Λ hR hγ₀ (Γ 1) (hlow 1) (hC1 1) (hder 1) t ht
  have hΛ : Λ / γ₀ ^ 2 ≤ |Λ| / γ₀ ^ 2 := div_le_div_of_nonneg_right (le_abs_self Λ) (by positivity)
  have hΛ' : Λ / γ₀ ^ 2 * ‖t‖ ≤ |Λ| / γ₀ ^ 2 * ‖t‖ :=
    mul_le_mul_of_nonneg_right hΛ (norm_nonneg _)
  have e : (Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹ =
      ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹) + ((Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) := by ring
  rw [e]
  calc _ ≤ |(Γ 0 t)⁻¹ - (Γ 0 0)⁻¹| + |(Γ 1 t)⁻¹ - (Γ 1 0)⁻¹| := abs_add_le _ _
    _ ≤ 2 * (|Λ| / γ₀ ^ 2) * ‖t‖ := by linarith

theorem section8_swc_forcing_li {d : ℕ} (R γ₀ cE : ℝ) (hγ₀ : 0 < γ₀) (hcE : 0 ≤ cE)
    (Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (hlow : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, γ₀ ≤ Γ i t)
    (hC1 : ∀ i, ContDiffOn ℝ 1 (Γ i) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))
    (hex : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      |(Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹| ≤ cE * ‖t‖)
    (b G₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hb : MemLp b 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)))
    (hG₂ : LocallyIntegrableOn G₂ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) volume) :
    LocallyIntegrableOn
      (fun t => G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) volume := by
  have hi : ∀ i, ContinuousOn (fun t => (Γ i t)⁻¹) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
    fun i => ((hC1 i).continuousOn).inv₀ (fun t ht => (lt_of_lt_of_le hγ₀ (hlow i t ht)).ne')
  have hcont : ContinuousOn
      (fun t => (Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
    (((hi 0).sub continuousOn_const).add (hi 1)).sub continuousOn_const
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hbi : Integrable b (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    hb.integrable one_le_two
  have hint : Integrable
      (fun t => ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
    refine Integrable.mono' (hbi.norm.const_mul (cE * R))
      ((hcont.aestronglyMeasurable measurableSet_ball).mul hb.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin d)))
      (ε := R))] with t ht
    have htR : ‖t‖ < R := by simpa using ht
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      ((hex t ht).trans (mul_le_mul_of_nonneg_left htR.le hcE)) (norm_nonneg _)
  exact hG₂.add (locallyIntegrableOn_of_locallyIntegrable_restrict hint.locallyIntegrable)

end PaperFormalization.Internal
