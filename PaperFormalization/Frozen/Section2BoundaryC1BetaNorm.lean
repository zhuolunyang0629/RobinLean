module

public import PaperFormalization.Frozen.Section2C1BetaNorm

/-! # Boundary C¹,β extension norm -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Section2

noncomputable def section2BoundaryC1BetaNorm {n : ℕ} (β : ℝ≥0)
    (S : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ⨅ (F : EuclideanSpace ℝ (Fin n) → ℝ) (hF : ContDiff ℝ 1 F) (_ : Set.EqOn F f S),
    section2C1BetaNorm β Set.univ ⟨F, fun x _ => hF.differentiable_one x⟩

end PaperFormalization.Section2

end
