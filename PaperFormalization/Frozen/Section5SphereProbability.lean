module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-! # Normalized spherical surface measure

Normalized surface measure on ∂B_R, for the sphere averages of Sections 5–6.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Section5

noncomputable def section5SphereProbability (d : ℕ) (_hd : 1 ≤ d)
    (R : ℝ) (_hR : 0 < R) : Measure (EuclideanSpace ℝ (Fin d)) :=
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R
  let H : Measure (EuclideanSpace ℝ (Fin d)) :=
    Measure.euclideanHausdorffMeasure (d - 1)
  (H S)⁻¹ • H.restrict S

end PaperFormalization.Section5

end
