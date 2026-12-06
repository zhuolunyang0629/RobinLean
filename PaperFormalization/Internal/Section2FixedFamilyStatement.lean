module

public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3GapSet
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Connected.Basic

/-! # Statement: fixed-family separation (proof-free)

`fixed_family_separation_statement` is a proof-free proposition. The abbreviations `E`/`O` are
declared in the namespace `Section2FixedFamily` (the name `PaperFormalization.Internal.E` is taken
by `Section4FibreMeasure`). The proof is in `Section2FixedFamilySeparation`. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal.Section2FixedFamily

/-- Euclidean `n`-space (abbreviation). -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- Open subsets of Euclidean `n`-space (abbreviation). -/
abbrev O (n : ℕ) := TopologicalSpace.Opens (E n)

end PaperFormalization.Internal.Section2FixedFamily

namespace PaperFormalization.Internal

open Section2FixedFamily

/-- Fixed-family separation. -/
def fixed_family_separation_statement : Prop := ∀
    (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (R₀ s : ℝ)
    (B : Fin 2 → O n),
  0 < R₀ → 0 < s → s < R₀ →
  (∀ i, Bornology.IsBounded (B i : Set (E n))) →
  (∀ i, IsConnected (B i : Set (E n))) →
  (∀ i, section2_has_c1beta_boundary β (B i)) →
  ∃ r : ℝ, 0 < r ∧ ∀
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (h : Fin 2 → E (n - 1) → ℝ) (c₁ c₂ : ℝ),
    0 < c₁ → 0 < c₂ → Section3.section3_graph_geometry R₀ c₁ c₂ h →
    closure (B 0 : Set (E n)) ∩ closure (B 1 : Set (E n)) = {0} →
    (∀ i, Section3.section3Graph 0 Q 0 R₀ h i ⊆ frontier (B i : Set (E n))) →
    ∀ (ε : ℝ), 0 < ε → ∀ (a : E n) (D : Fin 2 → O n),
    (∀ i, (D i : Set (E n)) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : E (n - 1)), (1 : ℝ)))) '' (B i : Set (E n))) →
    (∀ x ∈ (D 0 : Set (E n)), ∀ y ∈ (D 1 : Set (E n)), ε ≤ dist x y) →
    let U := (closure ((D 0 : Set (E n)) ∪ D 1))ᶜ
    ∀ x ∈ U \ Section3.section3GapSet U a Q ε R₀ h 0 s,
      r ≤ Metric.infDist x (D 0 : Set (E n)) ∨
      r ≤ Metric.infDist x (D 1 : Set (E n))

end PaperFormalization.Internal

end
