module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! # Volume average -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace PaperFormalization.Section3

noncomputable def section3Mean {d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  average (volume.restrict S) f

end PaperFormalization.Section3

end
