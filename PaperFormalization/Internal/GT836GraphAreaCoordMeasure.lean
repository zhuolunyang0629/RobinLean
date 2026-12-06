module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# V04c: transfer of restricted Euclidean Hausdorff measure along measurable isometric embeddings
-/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

variable {X Y : Type*}
variable [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem gt836_map_restrict_preimage {f : X → Y} (hf : Isometry f) (hme : MeasurableEmbedding f)
    (d : ℕ) {s : Set Y} (hs : MeasurableSet s) (hsr : s ⊆ Set.range f) :
    ((Measure.euclideanHausdorffMeasure d : Measure X).restrict (f ⁻¹' s)).map f =
      (Measure.euclideanHausdorffMeasure d : Measure Y).restrict s := by
  rw [← hme.restrict_map, hf.map_euclideanHausdorffMeasure, Measure.restrict_restrict hs,
    Set.inter_eq_left.mpr hsr]

theorem gt836_integral_restrict_preimage {f : X → Y} (hf : Isometry f) (hme : MeasurableEmbedding f)
    (d : ℕ) {s : Set Y} (hs : MeasurableSet s) (hsr : s ⊆ Set.range f) (g : Y → ℝ) :
    ∫ y, g y ∂(Measure.euclideanHausdorffMeasure d : Measure Y).restrict s =
      ∫ x, g (f x) ∂(Measure.euclideanHausdorffMeasure d : Measure X).restrict (f ⁻¹' s) := by
  rw [← gt836_map_restrict_preimage hf hme d hs hsr, hme.integral_map]

theorem gt836_integrableOn_preimage {f : X → Y} (hf : Isometry f) (hme : MeasurableEmbedding f)
    (d : ℕ) {s : Set Y} (hs : MeasurableSet s) (hsr : s ⊆ Set.range f) (g : Y → ℝ) :
    IntegrableOn g s (Measure.euclideanHausdorffMeasure d : Measure Y) ↔
      IntegrableOn (fun x => g (f x)) (f ⁻¹' s) (Measure.euclideanHausdorffMeasure d : Measure X) := by
  unfold IntegrableOn
  rw [← gt836_map_restrict_preimage hf hme d hs hsr, hme.integrable_map_iff]
  rfl

end PaperFormalization.Internal
