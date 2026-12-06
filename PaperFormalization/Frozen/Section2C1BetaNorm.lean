module

public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # All-pairs C¹,β quantity with differentiability guard -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Section2

noncomputable def section2C1BetaNorm {n : ℕ} (β : ℝ≥0)
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (v : {f : EuclideanSpace ℝ (Fin n) → ℝ // ∀ x ∈ S, DifferentiableAt ℝ f x}) : ℝ≥0∞ :=
  Section3.section3SupNorm S v.1 +
    Section3.section3SupNorm S (fderiv ℝ v.1) +
    Section3.section3HolderSeminorm β S (fderiv ℝ v.1)

end PaperFormalization.Section2

end
