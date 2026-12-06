module

public import PaperFormalization.Frozen.Section5SphereProbability
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # Dilation covariance of Section 5 sphere probability -/

set_option autoImplicit false

public section

open MeasureTheory Metric
open scoped NNReal ENNReal Pointwise

namespace PaperFormalization.Internal

/-- Positive dilation transports unit-sphere probability to radius-R probability. -/
theorem section5_sphere_scaling (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R) :
    Measure.map (fun t : EuclideanSpace ℝ (Fin d) => R • t)
        (PaperFormalization.Section5.section5SphereProbability d hd 1 zero_lt_one) =
      PaperFormalization.Section5.section5SphereProbability d hd R hR := by
  let H : Measure (EuclideanSpace ℝ (Fin d)) := Measure.euclideanHausdorffMeasure (d - 1)
  let c : ℝ≥0 := ‖R‖₊ ^ (d - 1)
  have hc : c ≠ 0 := pow_ne_zero _ (by simpa using hR.ne')
  have hf : Measurable (fun t : EuclideanSpace ℝ (Fin d) => R • t) :=
    (continuous_const_smul R :
      Continuous (fun t : EuclideanSpace ℝ (Fin d) => R • t)).measurable
  have hs : (fun t : EuclideanSpace ℝ (Fin d) => R • t) ⁻¹' sphere 0 R = sphere 0 1 := by
    ext t
    simp only [Set.mem_preimage, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR]
    exact ⟨fun h => (mul_left_cancel₀ hR.ne' (h.trans (mul_one R).symm)), fun h => by rw [h, mul_one]⟩
  have hm : H (sphere 0 R) = c • H (sphere 0 1) := by
    have hset : R • sphere (0 : EuclideanSpace ℝ (Fin d)) 1 = sphere 0 R := by
      rw [smul_sphere' hR.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hR, mul_one]
    simpa only [hset] using Measure.euclideanHausdorffMeasure_smul₀ (d - 1) hR.ne'
      (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hmap : H.map (fun t => R • t) = c⁻¹ • H := by
    ext s hs'
    rw [Measure.map_apply hf hs', Measure.smul_apply]
    have hhom : (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) R :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = (fun t => R • t) := by
      funext t
      simp only [AffineMap.homothety_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
    have h := euclideanHausdorffMeasure_homothety_preimage (d - 1)
      (0 : EuclideanSpace ℝ (Fin d)) hR.ne' s
    rw [hhom] at h
    simpa [H, c, inv_pow] using h
  have hrest : (H.restrict (sphere 0 1)).map (fun t => R • t) =
      c⁻¹ • H.restrict (sphere 0 R) := by
    rw [← hs, ← Measure.restrict_map hf isClosed_sphere.measurableSet, hmap,
      Measure.restrict_smul]
  change Measure.map (fun t => R • t) ((H (sphere 0 1))⁻¹ • H.restrict (sphere 0 1)) =
    (H (sphere 0 R))⁻¹ • H.restrict (sphere 0 R)
  rw [Measure.map_smul _ hf.aemeasurable, hrest, ENNReal.smul_def, smul_smul, hm]
  apply congrArg (fun a : ℝ≥0∞ => a • H.restrict (sphere 0 R))
  simp only [ENNReal.smul_def, smul_eq_mul]
  rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast hc)) (Or.inl ENNReal.coe_ne_top),
    ENNReal.coe_inv hc, mul_comm]


end PaperFormalization.Internal

end
