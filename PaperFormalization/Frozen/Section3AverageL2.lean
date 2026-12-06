module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! # Normalized L² seminorm -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Section3

noncomputable def section3AverageL2 {d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  eLpNorm f 2 ((volume S)⁻¹ • volume.restrict S)

end PaperFormalization.Section3

end
