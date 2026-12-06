module

public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Internal.Section2LinfBoundNegationOuter
public import PaperFormalization.Internal.Section2LinfBoundNegationInner

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal BigOperators
open PaperFormalization.Section2
open PaperFormalization.Internal

namespace PaperFormalization.Internal

variable
    (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (γ : ℝ) (hγ : 0 < γ)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))


theorem section2_linf_bound_solution_negation
    (hsol : is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u) :
    is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk (-φ) (-u) := by
  exact ⟨(section2_linf_bound_solution_negation_outer_clause n hn Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap γ hγ k hk φ u hsol).1,
    (section2_linf_bound_solution_negation_outer_clause n hn Ω D hΩ_bounded hΩ_lipschitz
      hD_lipschitz hD_inside hclearance hgap γ hγ k hk φ u hsol).2,
    section2_linf_bound_solution_negation_inner_clause n hn Ω D hΩ_bounded hΩ_lipschitz
      hD_lipschitz hD_inside hclearance hgap γ hγ k hk φ u hsol⟩
end PaperFormalization.Internal

end
