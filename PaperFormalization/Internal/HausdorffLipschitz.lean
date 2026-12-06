module

public import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# Lipschitz image bounds for normalized Hausdorff measure

The raw Hausdorff image bound passes to Euclidean Hausdorff measure by
multiplying by its common dimension-dependent normalization scalar.
-/

set_option autoImplicit false

public section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

/-- A Lipschitz map increases normalized `d`-dimensional Hausdorff measure by
at most the `d`th power of its Lipschitz constant, on every set. -/
theorem euclideanHausdorffMeasure_image_le_of_lipschitzOnWith
    {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (d : ℕ) {K : ℝ≥0} {f : X → Y} {s : Set X} (h : LipschitzOnWith K f s) :
    (euclideanHausdorffMeasure d : Measure Y) (f '' s) ≤
      (K : ℝ≥0∞) ^ d * (euclideanHausdorffMeasure d : Measure X) s := by
  have hraw : (hausdorffMeasure (d : ℝ) : Measure Y) (f '' s) ≤
      (K : ℝ≥0∞) ^ d * (hausdorffMeasure (d : ℝ) : Measure X) s := by
    simpa only [ENNReal.rpow_natCast] using
      h.hausdorffMeasure_image_le (Nat.cast_nonneg d)
  simp only [euclideanHausdorffMeasure_def, coe_nnreal_smul_apply]
  rw [mul_left_comm ((K : ℝ≥0∞) ^ d)]
  exact mul_le_mul_right hraw _

end PaperFormalization.Internal

end
