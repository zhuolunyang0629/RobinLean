module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Real

/-! # Extended pointwise supremum norm -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal

namespace PaperFormalization.Section3

noncomputable def section3SupNorm {d : ℕ} {F : Type*}
    [SeminormedAddCommGroup F]
    (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → F) : ℝ≥0∞ :=
  ⨆ x : S, ENNReal.ofReal ‖f x‖

end PaperFormalization.Section3

end
