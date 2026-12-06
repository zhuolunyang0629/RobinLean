module

public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.Section2C1BetaBoundaryCharacter

/-! # Statement: fixed-shape `C¹,β` character (proof-free)

`section2_fixed_shape_character_statement` is a proof-free proposition. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal

/-- Fixed-shape character: a bounded open set with `C¹,β` boundary has a uniform chart radius and
`C¹,β` chart bound, i.e. the frozen `section2_c1beta_boundary_character` (compactness of the frontier and
recentring of charts). -/
def section2_fixed_shape_character_statement : Prop :=
  ∀ (n : ℕ) (β : ℝ≥0) (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin n))) →
  Section2.section2_has_c1beta_boundary β B →
  ∃ r M : ℝ, Section2.section2_c1beta_boundary_character β r M B

end PaperFormalization.Internal

end
