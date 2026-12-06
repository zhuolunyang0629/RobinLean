module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

abbrev section2_a32_space (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

abbrev section2_a32_opens (n : ℕ) :=
  TopologicalSpace.Opens (section2_a32_space n)

noncomputable abbrev section2_a32_surface {n : ℕ}
    (W : TopologicalSpace.Opens (section2_a32_space n)) :
    Measure (section2_a32_space n) :=
  (Measure.euclideanHausdorffMeasure (n - 1)).restrict
    (frontier (W : Set (section2_a32_space n)))

end PaperFormalization.Internal

end
