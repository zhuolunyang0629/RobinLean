module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The affine chart `y ↦ z₀ + ρ • T y` for the ball form of Dong 2.7

Section 3 Dong ball transport, helper: the chart from the unit ball onto `B(z₀, ρ)`, its inverse, the image of
Lebesgue measure (`ρ⁻ⁿ •` volume), and the resulting change of variables for set integrals, a.e.
statements, strong measurability and `eLpNorm`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)

/-- The affine chart `y ↦ z₀ + ρ • T y` used to move Dong's unit-ball estimate to `B(z₀, ρ)`. -/
noncomputable def section3DongBallChart {n : ℕ} (T : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) (z₀ : 𝔼 n) (ρ : ℝ)
    (y : 𝔼 n) : 𝔼 n :=
  z₀ + ρ • T y

/-- The inverse chart `x ↦ T⁻¹ (ρ⁻¹ • (x - z₀))`. -/
noncomputable def section3DongBallChartInv {n : ℕ} (T : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) (z₀ : 𝔼 n) (ρ : ℝ)
    (x : 𝔼 n) : 𝔼 n :=
  T.symm (ρ⁻¹ • (x - z₀))

section Chart

variable {n : ℕ} (T : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) (z₀ : 𝔼 n) {ρ : ℝ}

theorem section3DongBallChartInv_chart (hρ : ρ ≠ 0) (y : 𝔼 n) :
    section3DongBallChartInv T z₀ ρ (section3DongBallChart T z₀ ρ y) = y := by
  simp [section3DongBallChartInv, section3DongBallChart, smul_smul, inv_mul_cancel₀ hρ]

theorem section3DongBallChart_chartInv (hρ : ρ ≠ 0) (x : 𝔼 n) :
    section3DongBallChart T z₀ ρ (section3DongBallChartInv T z₀ ρ x) = x := by
  simp [section3DongBallChartInv, section3DongBallChart, smul_smul, mul_inv_cancel₀ hρ]

/-- The chart as a homeomorphism. -/
noncomputable def section3DongBallHomeomorph (hρ : ρ ≠ 0) : 𝔼 n ≃ₜ 𝔼 n where
  toFun := section3DongBallChart T z₀ ρ
  invFun := section3DongBallChartInv T z₀ ρ
  left_inv := section3DongBallChartInv_chart T z₀ hρ
  right_inv := section3DongBallChart_chartInv T z₀ hρ
  continuous_toFun := by
    unfold section3DongBallChart
    fun_prop
  continuous_invFun := by
    unfold section3DongBallChartInv
    fun_prop

theorem section3DongBallChart_measurableEmbedding (hρ : ρ ≠ 0) :
    MeasurableEmbedding (section3DongBallChart T z₀ ρ) :=
  (section3DongBallHomeomorph T z₀ hρ).measurableEmbedding

theorem section3DongBallChart_dist (hρ : 0 < ρ) (y y' : 𝔼 n) :
    dist (section3DongBallChart T z₀ ρ y) (section3DongBallChart T z₀ ρ y') = ρ * dist y y' := by
  simp only [section3DongBallChart, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub,
    ← map_sub, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos hρ]

theorem section3DongBallChartInv_dist (hρ : 0 < ρ) (x x' : 𝔼 n) :
    dist (section3DongBallChartInv T z₀ ρ x) (section3DongBallChartInv T z₀ ρ x') =
      ρ⁻¹ * dist x x' := by
  rw [← section3DongBallChart_chartInv T z₀ hρ.ne' x,
    ← section3DongBallChart_chartInv T z₀ hρ.ne' x', section3DongBallChart_dist T z₀ hρ,
    section3DongBallChartInv_chart T z₀ hρ.ne', section3DongBallChartInv_chart T z₀ hρ.ne',
    ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]

theorem section3DongBallChart_mem_ball_iff (hρ : 0 < ρ) (r : ℝ) (y : 𝔼 n) :
    section3DongBallChart T z₀ ρ y ∈ Metric.ball z₀ (ρ * r) ↔ y ∈ Metric.ball 0 r := by
  have h := section3DongBallChart_dist T z₀ hρ y 0
  have h0 : section3DongBallChart T z₀ ρ 0 = z₀ := by simp [section3DongBallChart]
  rw [h0] at h
  rw [Metric.mem_ball, Metric.mem_ball, h]
  exact mul_lt_mul_iff_of_pos_left hρ

theorem section3DongBallChart_preimage_ball (hρ : 0 < ρ) (r : ℝ) :
    section3DongBallChart T z₀ ρ ⁻¹' Metric.ball z₀ (ρ * r) = Metric.ball 0 r := by
  ext y
  exact section3DongBallChart_mem_ball_iff T z₀ hρ r y

theorem section3DongBallChartInv_mem_ball (hρ : 0 < ρ) (r : ℝ) {x : 𝔼 n}
    (hx : x ∈ Metric.ball z₀ (ρ * r)) : section3DongBallChartInv T z₀ ρ x ∈ Metric.ball 0 r := by
  rw [← section3DongBallChart_mem_ball_iff T z₀ hρ, section3DongBallChart_chartInv T z₀ hρ.ne']
  exact hx

theorem section3DongBallChart_map_volume (hρ : 0 < ρ) :
    Measure.map (section3DongBallChart T z₀ ρ) volume = ENNReal.ofReal ((ρ ^ n)⁻¹) • volume := by
  have hm := section3DongBallChart_measurableEmbedding T z₀ hρ.ne'
  ext s hs
  rw [hm.map_apply, Measure.smul_apply, smul_eq_mul]
  have hpre : section3DongBallChart T z₀ ρ ⁻¹' s =
      T ⁻¹' ((fun v : 𝔼 n => ρ • v) ⁻¹' ((fun v : 𝔼 n => z₀ + v) ⁻¹' s)) := rfl
  have hms : MeasurableSet ((fun v : 𝔼 n => ρ • v) ⁻¹' ((fun v : 𝔼 n => z₀ + v) ⁻¹' s)) :=
    (measurable_const_smul ρ) ((measurable_const_add z₀) hs)
  rw [hpre, (LinearIsometryEquiv.measurePreserving T).measure_preimage hms.nullMeasurableSet,
    Measure.addHaar_preimage_smul volume hρ.ne', measure_preimage_add,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity)]

theorem section3DongBallChart_map_restrict (hρ : 0 < ρ) (r : ℝ) :
    Measure.map (section3DongBallChart T z₀ ρ) (volume.restrict (Metric.ball 0 r)) =
      ENNReal.ofReal ((ρ ^ n)⁻¹) • volume.restrict (Metric.ball z₀ (ρ * r)) := by
  have hm := section3DongBallChart_measurableEmbedding T z₀ hρ.ne'
  rw [← section3DongBallChart_preimage_ball T z₀ hρ r, ← hm.restrict_map,
    section3DongBallChart_map_volume T z₀ hρ, Measure.restrict_smul]

theorem section3DongBallChart_setIntegral (hρ : 0 < ρ) (r : ℝ) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (φ : 𝔼 n → G) :
    ∫ y in Metric.ball 0 r, φ (section3DongBallChart T z₀ ρ y) =
      (ρ ^ n)⁻¹ • ∫ x in Metric.ball z₀ (ρ * r), φ x := by
  have hm := section3DongBallChart_measurableEmbedding T z₀ hρ.ne'
  rw [← hm.integral_map φ, section3DongBallChart_map_restrict T z₀ hρ r, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

theorem section3DongBallChart_ae_iff (hρ : 0 < ρ) (r : ℝ) (p : 𝔼 n → Prop) :
    (∀ᵐ x ∂volume.restrict (Metric.ball z₀ (ρ * r)), p x) ↔
      ∀ᵐ y ∂volume.restrict (Metric.ball 0 r), p (section3DongBallChart T z₀ ρ y) := by
  have hm := section3DongBallChart_measurableEmbedding T z₀ hρ.ne'
  rw [← hm.ae_map_iff, section3DongBallChart_map_restrict T z₀ hρ r,
    Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr (by positivity)).ne']

theorem section3DongBallChart_aestronglyMeasurable (hρ : 0 < ρ) (r : ℝ) {G : Type*}
    [TopologicalSpace G] {φ : 𝔼 n → G}
    (hφ : AEStronglyMeasurable φ (volume.restrict (Metric.ball z₀ (ρ * r)))) :
    AEStronglyMeasurable (fun y => φ (section3DongBallChart T z₀ ρ y))
      (volume.restrict (Metric.ball 0 r)) := by
  have hm := section3DongBallChart_measurableEmbedding T z₀ hρ.ne'
  change AEStronglyMeasurable (φ ∘ section3DongBallChart T z₀ ρ) (volume.restrict (Metric.ball 0 r))
  rw [← hm.aestronglyMeasurable_map_iff, section3DongBallChart_map_restrict T z₀ hρ r]
  exact hφ.smul_measure _

theorem section3DongBallChart_eLpNorm (hρ : 0 < ρ) (r : ℝ) {G : Type*}
    [NormedAddCommGroup G] {φ : 𝔼 n → G}
    (hφ : AEStronglyMeasurable φ (volume.restrict (Metric.ball z₀ (ρ * r)))) {p : ℝ≥0∞}
    (hp : p ≠ ∞) :
    eLpNorm (fun y => φ (section3DongBallChart T z₀ ρ y)) p (volume.restrict (Metric.ball 0 r)) =
      ENNReal.ofReal ((ρ ^ n)⁻¹) ^ (1 / p).toReal •
        eLpNorm φ p (volume.restrict (Metric.ball z₀ (ρ * r))) := by
  have hm := section3DongBallChart_measurableEmbedding T z₀ hρ.ne'
  have hcomp : (fun y => φ (section3DongBallChart T z₀ ρ y)) = φ ∘ section3DongBallChart T z₀ ρ :=
    rfl
  rw [hcomp, ← hm.eLpNorm_map_measure, section3DongBallChart_map_restrict T z₀ hρ r,
    eLpNorm_smul_measure_of_ne_top hp _ _ hφ]

theorem section3DongBallChart_hasFDerivAt (y : 𝔼 n) :
    HasFDerivAt (section3DongBallChart T z₀ ρ)
      (ρ • (T.toContinuousLinearEquiv : 𝔼 n →L[ℝ] 𝔼 n)) y := by
  have h := ((ρ • (T.toContinuousLinearEquiv : 𝔼 n →L[ℝ] 𝔼 n)).hasFDerivAt (x := y)).const_add z₀
  exact h

theorem section3DongBallChartInv_hasFDerivAt (x : 𝔼 n) :
    HasFDerivAt (section3DongBallChartInv T z₀ ρ)
      (ρ⁻¹ • (T.symm.toContinuousLinearEquiv : 𝔼 n →L[ℝ] 𝔼 n)) x := by
  have h := ((ρ⁻¹ • (T.symm.toContinuousLinearEquiv : 𝔼 n →L[ℝ] 𝔼 n)).hasFDerivAt
    (x := x - z₀)).comp x ((hasFDerivAt_id x).sub_const z₀)
  convert h using 1
  · ext x'
    simp [section3DongBallChartInv]
  · ext v
    simp

theorem section3DongBallChartInv_contDiff {k : WithTop ℕ∞} :
    ContDiff ℝ k (section3DongBallChartInv T z₀ ρ) := by
  have h : ContDiff ℝ k (fun x : 𝔼 n => ρ⁻¹ • (x - z₀)) :=
    (contDiff_id.sub contDiff_const).const_smul ρ⁻¹
  exact T.symm.contDiff.comp h

theorem section3DongBallChart_contDiff {k : WithTop ℕ∞} :
    ContDiff ℝ k (section3DongBallChart T z₀ ρ) := by
  have h : ContDiff ℝ k (fun y : 𝔼 n => ρ • T y) := T.contDiff.const_smul ρ
  exact contDiff_const.add h


theorem section3DongBallChart_fderiv (y : 𝔼 n) :
    fderiv ℝ (section3DongBallChart T z₀ ρ) y =
      ρ • (T.toContinuousLinearEquiv : 𝔼 n →L[ℝ] 𝔼 n) :=
  (section3DongBallChart_hasFDerivAt T z₀ y).fderiv

theorem section3DongBallChartInv_fderiv (x : 𝔼 n) :
    fderiv ℝ (section3DongBallChartInv T z₀ ρ) x =
      ρ⁻¹ • (T.symm.toContinuousLinearEquiv : 𝔼 n →L[ℝ] 𝔼 n) :=
  (section3DongBallChartInv_hasFDerivAt T z₀ x).fderiv


end Chart

end PaperFormalization.Internal

end
