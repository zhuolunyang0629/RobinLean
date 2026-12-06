module

public import PaperFormalization.Internal.GT836NormalLiftKernelAverage
public import PaperFormalization.Internal.GT836NormalLiftScaleDerivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Spatial and scale derivatives of the variable-scale average as kernel averages -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff Convolution

namespace PaperFormalization.Internal

variable {d : ℕ}

/-- Spatial derivative of the variable-scale average as a kernel average. -/
theorem gt836_mollify_fderiv_eq_kernelAverage
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Continuous h) {t : ℝ} (ht : t ≠ 0)
    (y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (gt836_mollify ρ h t) y = t⁻¹ • gt836_kernelAverage (fderiv ℝ ρ) h t y := by
  let H : EuclideanSpace ℝ (Fin d) → ℝ := fun z => h (t • z)
  have hH : Continuous H := hh.comp (continuous_const_smul t)
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    t⁻¹ • ContinuousLinearMap.id ℝ _
  have hM : gt836_mollify ρ h t = (gt836_mollify ρ H 1) ∘ L := by
    funext x
    change (∫ z, ρ z • h (x - t • z)) =
      ∫ z, ρ z • h (t • (t⁻¹ • x - (1 : ℝ) • z))
    simp only [one_smul, smul_sub, smul_inv_smul₀ ht]
  have hconv : gt836_mollify ρ H 1 =
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) := by
    funext x
    simp only [gt836_mollify, one_smul]
    rfl
  have hd1 := hc.hasFDerivAt_convolution_left (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ) (hρ.of_le (by simp)) hH.locallyIntegrable (L y)
  rw [← hconv] at hd1
  have hd := hd1.comp y L.hasFDerivAt
  rw [← hM] at hd
  rw [hd.fderiv, convolution_def]
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (EuclideanSpace ℝ (Fin d)))
        (fderiv ℝ ρ z) (H (L y - z)) = h (y - t • z) • fderiv ℝ ρ z := by
    intro z
    have harg : t • (L y - z) = y - t • z := by
      simp only [L, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_sub,
        smul_inv_smul₀ ht]
    ext v
    change fderiv ℝ ρ z v * H (L y - z) = h (y - t • z) * fderiv ℝ ρ z v
    rw [show H (L y - z) = h (y - t • z) from congrArg h harg]
    ring
  simp only [hpt, L, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  rfl

/-- Scale derivative of the variable-scale average as a kernel average. -/
theorem gt836_mollify_scale_deriv_eq_kernelAverage
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Continuous h) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s => gt836_mollify ρ h s x) t =
      -(t⁻¹) * gt836_kernelAverage (gt836_scaleKernelGenerator ρ) h t x := by
  let κ := gt836_scaleKernelGenerator ρ
  have hscaled := Measure.integral_comp_smul volume
    (fun z : EuclideanSpace ℝ (Fin d) => κ z * h (x - t • z)) t⁻¹
  have hcoeff : |((t⁻¹) ^ d)⁻¹| = t ^ d := by
    rw [inv_pow, inv_inv, abs_of_pos (pow_pos ht d)]
  have hchange :
      (∫ z, κ (t⁻¹ • z) * h (x - z)) =
        t ^ d * (∫ z, κ z * h (x - t • z)) := by
    simpa only [finrank_euclideanSpace_fin, smul_inv_smul₀ ht.ne',
      hcoeff, smul_eq_mul] using hscaled
  rw [gt836_mollify_scale_derivative_identity hρ hs hh ht x]
  rw [show (∫ z, (-(t ^ (d + 1))⁻¹ * κ (t⁻¹ • z)) * h (x - z)) =
      (-(t ^ (d + 1))⁻¹) * (∫ z, κ (t⁻¹ • z) * h (x - z)) by
        calc
          _ = ∫ z, (-(t ^ (d + 1))⁻¹) * (κ (t⁻¹ • z) * h (x - z)) := by
            congr 1
            funext z
            ring
          _ = _ := integral_const_mul _ _]
  rw [hchange]
  have hp : -(t ^ (d + 1))⁻¹ * t ^ d = -(t⁻¹) := by
    rw [pow_succ]
    field_simp [ht.ne']
  rw [← mul_assoc, hp]
  congr 1
  unfold gt836_kernelAverage
  congr 1
  funext z
  rw [smul_eq_mul, mul_comm]

end PaperFormalization.Internal

end
