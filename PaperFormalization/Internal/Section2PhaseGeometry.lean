module

public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.Topology.MetricSpace.Bounded
import PaperFormalization.Internal.Section2PhaseGeometryLemmas

/-! # Geometry of the two phases -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

theorem section2_phase_geometry
    (n : ℕ)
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
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y) :
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩
    let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
    (Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n))) ∧
        Geometry.has_lipschitz_boundary U) ∧
      (Bornology.IsBounded (V : Set (EuclideanSpace ℝ (Fin n))) ∧
        Geometry.has_lipschitz_boundary V) := by
  dsimp only
  let V := D 0 ⊔ D 1
  let E : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(closure (V : Set (EuclideanSpace ℝ (Fin n))))ᶜ, isClosed_closure.isOpen_compl⟩
  obtain ⟨ε, hε, hsep⟩ := hgap
  have hdisjoint : Disjoint (frontier (D 0 : Set (EuclideanSpace ℝ (Fin n))))
      (frontier (D 1 : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    have h := phase_dist_closures hsep x (frontier_subset_closure hx0)
      x (frontier_subset_closure hx1)
    rw [dist_self] at h
    exact (not_le_of_gt hε) h
  have hV : Geometry.has_lipschitz_boundary V :=
    phase_boundary_union (D 0) (D 1) (hD_lipschitz 0) (hD_lipschitz 1) hdisjoint
  have hE : Geometry.has_lipschitz_boundary E := phase_boundary_exterior V hV
  obtain ⟨ρ, hρ, hclear⟩ := hclearance
  have houter : Disjoint (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (frontier (E : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [Set.disjoint_left]
    intro x hxΩ hxE
    have hxV : x ∈ closure (V : Set (EuclideanSpace ℝ (Fin n))) := by
      have hfront : x ∈ frontier (closure (V : Set (EuclideanSpace ℝ (Fin n)))) := by
        change x ∈ frontier ((closure (V : Set (EuclideanSpace ℝ (Fin n))))ᶜ) at hxE
        rwa [frontier_compl] at hxE
      exact frontier_subset_closure (frontier_closure_subset hfront)
    have h := phase_dist_closures hclear x hxV x (subset_closure hxΩ)
    rw [dist_self] at h
    exact (not_le_of_gt hρ) h
  refine ⟨⟨hΩ_bounded.subset (fun x hx => hx.1), ?_⟩,
    ⟨hΩ_bounded.subset ?_, hV⟩⟩
  · exact phase_boundary_inter Ω E hΩ_lipschitz hE houter
  · intro x hx
    rcases hx with hx | hx
    · exact hD_inside 0 hx
    · exact hD_inside 1 hx

end PaperFormalization.Internal

end
