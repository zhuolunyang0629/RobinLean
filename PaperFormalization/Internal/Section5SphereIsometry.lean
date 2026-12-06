module

public import PaperFormalization.Frozen.Section5SphereProbability

/-! # Orthogonal invariance of Section 5 sphere probability -/

set_option autoImplicit false

public section

open MeasureTheory Metric
open scoped NNReal ENNReal Pointwise

namespace PaperFormalization.Internal

/-- S03: every real linear isometry equivalence preserves the sphere probability. -/
theorem section5_sphere_isometry (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Measure.map Q (PaperFormalization.Section5.section5SphereProbability d hd R hR) =
      PaperFormalization.Section5.section5SphereProbability d hd R hR := by
  let H : Measure (EuclideanSpace ℝ (Fin d)) := Measure.euclideanHausdorffMeasure (d - 1)
  have hs : Q ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin d)) R = sphere 0 R := by
    ext t
    simp only [Set.mem_preimage, mem_sphere_zero_iff_norm, Q.norm_map]
  have hm : H.map Q = H := Q.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (d - 1) |>.map_eq
  have hrest : (H.restrict (sphere 0 R)).map Q = H.restrict (sphere 0 R) := by
    rw [← hs, ← Measure.restrict_map Q.continuous.measurable isClosed_sphere.measurableSet, hm, hs]
  change Measure.map Q ((H (sphere 0 R))⁻¹ • H.restrict (sphere 0 R)) =
    (H (sphere 0 R))⁻¹ • H.restrict (sphere 0 R)
  rw [Measure.map_smul _ Q.continuous.measurable.aemeasurable, hrest]


end PaperFormalization.Internal

end
