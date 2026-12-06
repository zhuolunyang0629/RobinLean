module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import Mathlib.Analysis.InnerProductSpace.ProdL2

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- Thick-gap patch: points of the quarter gap are either near an
inclusion with a good frontier point, or have a ball inside `U`. -/
@[expose] def thick_gap_patch_statement : Prop :=
  ∀ (n : ℕ) (R₀ η ε : ℝ), 0 < R₀ → 0 < η → η ≤ 1 → η ≤ ε →
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (a : EuclideanSpace ℝ (Fin n))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  (∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω) →
  (∃ ρ : ℝ, 1 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y) →
  (∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y) →
  ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1).Nonempty →
  (∀ i, ContinuousOn (h i) (Metric.ball 0 R₀)) →
  (∀ i, Section3.section3Graph a Q ε R₀ h i ⊆ closure (D i : Set (EuclideanSpace ℝ (Fin n)))) →
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
  Section3.section3GapSet Set.univ a Q ε R₀ h 0 R₀ ⊆ U →
  ∀ x ∈ Section3.section3GapSet U a Q ε R₀ h 0 (R₀ / 4),
    (Metric.infDist x ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) < η / 8 ∧
     ∃ (i : Fin 2) (x₀ : EuclideanSpace ℝ (Fin n)),
      x₀ ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ∧ dist x x₀ < η / 8 ∧
      Metric.ball x₀ (η / 2) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∀ l : Fin 2, l ≠ i →
        Disjoint (Metric.ball x₀ (η / 2)) (closure (D l : Set (EuclideanSpace ℝ (Fin n))))) ∨
    (η / 8 ≤ Metric.infDist x ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) ∧
      Metric.ball x (min (η / 16) (R₀ / 2)) ⊆ U)

end PaperFormalization.Internal
