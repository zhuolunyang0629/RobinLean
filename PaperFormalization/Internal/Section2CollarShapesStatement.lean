module

public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Connected.Basic

/-! # Section 2 statement: collar shapes

Proof-free proposition definition. The theorem proving it is `section2_collar_shapes`
in `Section2CollarShapes`. -/

set_option autoImplicit false

public section

open scoped NNReal

namespace PaperFormalization.Internal

/-- Collar shapes for the localisation: finitely many fixed bounded connected `C¹,β` open sets
disjoint from `closure B` such that, for small `r`, every exterior half-ball `B(x₀,4r) \ closure B` at a
boundary point lies in one of them and `∂B ∩ B(x₀,4r)` lies in its frontier (components of
`B(0,R) \ closure B`; several when `B` has holes). -/
@[expose] def section2_collar_shapes_statement : Prop :=
  ∀ (n : ℕ) (β : ℝ≥0) (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin n))) →
  Section2.section2_has_c1beta_boundary β B →
  ∃ (r₀ : ℝ) (m : ℕ) (K : Fin m → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), 0 < r₀ ∧
    (∀ l, Bornology.IsBounded (K l : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsConnected (K l : Set (EuclideanSpace ℝ (Fin n))) ∧
      Section2.section2_has_c1beta_boundary β (K l) ∧
      Disjoint (K l : Set (EuclideanSpace ℝ (Fin n))) (closure (B : Set (EuclideanSpace ℝ (Fin n))))) ∧
    ∀ x₀ ∈ frontier (B : Set (EuclideanSpace ℝ (Fin n))), ∃ l : Fin m,
      Metric.ball x₀ (4 * r₀) \ closure (B : Set (EuclideanSpace ℝ (Fin n))) ⊆ (K l : Set (EuclideanSpace ℝ (Fin n))) ∧
      frontier (B : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x₀ (4 * r₀) ⊆
        frontier (K l : Set (EuclideanSpace ℝ (Fin n)))

end PaperFormalization.Internal

end
