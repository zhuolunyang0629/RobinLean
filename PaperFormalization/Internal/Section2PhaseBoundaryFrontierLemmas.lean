module

public import PaperFormalization.Internal.Section2PhaseBoundaryLemmas
import PaperFormalization.Internal.Section2PhaseGeometryLemmas
import Mathlib.Topology.Closure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! # Inclusion frontiers in the two Section 2 phases -/

set_option autoImplicit false

public section

open Set

namespace PaperFormalization.Internal

/-- Each inclusion frontier is part of the outer phase frontier. -/
theorem phase_frontier_inclusion_subset_outer_helper
    (n : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y) :
    ∀ i, frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      frontier ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) := by
  have hDcl := phase_closure_inclusion_helper n Ω D hD_inside hclearance
  obtain ⟨ε, hε, hsep⟩ := hgap
  intro i
  fin_cases i
  · intro x hx
    change x ∈ frontier (D 0 : Set (EuclideanSpace ℝ (Fin n))) at hx
    have hxDcl : x ∈ closure (D 0 : Set (EuclideanSpace ℝ (Fin n))) :=
      frontier_subset_closure hx
    have hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := hDcl 0 hxDcl
    obtain ⟨δΩ, hδΩ, hballΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen x hxΩ
    have hxext := phase_boundary_exterior_accumulation (D 0) (hD_lipschitz 0) x hx
    have hxUcl : x ∈ closure
        ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
          closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) := by
      apply mem_closure_iff.mpr
      intro s hs hxs
      obtain ⟨δs, hδs, hballS⟩ := Metric.isOpen_iff.mp hs x hxs
      let r := min δs (min δΩ (ε / 2))
      have hr : 0 < r := lt_min hδs (lt_min hδΩ (by positivity))
      have hrS : r ≤ δs := min_le_left _ _
      have hrΩ : r ≤ δΩ := (min_le_right _ _).trans (min_le_left _ _)
      have hrhalf : r ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
      obtain ⟨z, hzball, hzoutside⟩ := mem_closure_iff.mp hxext
        (Metric.ball x r) Metric.isOpen_ball (Metric.mem_ball_self hr)
      have hzΩ : z ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        hballΩ (Metric.ball_subset_ball hrΩ hzball)
      have hdistlt : dist x z < ε := by
        calc
          dist x z = dist z x := dist_comm _ _
          _ < r := Metric.mem_ball.mp hzball
          _ ≤ ε / 2 := hrhalf
          _ < ε := half_lt_self hε
      have hznot1 : z ∉ closure (D 1 : Set (EuclideanSpace ℝ (Fin n))) := by
        intro hz1
        have hdist := phase_dist_closures hsep x hxDcl z hz1
        exact (not_lt_of_ge hdist) hdistlt
      have hznotB : z ∉ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
        rw [closure_union]
        intro hz
        exact hz.elim hzoutside hznot1
      exact ⟨z, hballS (Metric.ball_subset_ball hrS hzball), ⟨hzΩ, hznotB⟩⟩
    have hxB : x ∈ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) :=
      closure_mono subset_union_left hxDcl
    have hxnotU : x ∉
        (Ω : Set (EuclideanSpace ℝ (Fin n))) \
          closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
      intro hxU
      exact hxU.2 hxB
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hxUcl, subset_closure hxnotU⟩
  · intro x hx
    change x ∈ frontier (D 1 : Set (EuclideanSpace ℝ (Fin n))) at hx
    have hxDcl : x ∈ closure (D 1 : Set (EuclideanSpace ℝ (Fin n))) :=
      frontier_subset_closure hx
    have hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := hDcl 1 hxDcl
    obtain ⟨δΩ, hδΩ, hballΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen x hxΩ
    have hxext := phase_boundary_exterior_accumulation (D 1) (hD_lipschitz 1) x hx
    have hxUcl : x ∈ closure
        ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
          closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) := by
      apply mem_closure_iff.mpr
      intro s hs hxs
      obtain ⟨δs, hδs, hballS⟩ := Metric.isOpen_iff.mp hs x hxs
      let r := min δs (min δΩ (ε / 2))
      have hr : 0 < r := lt_min hδs (lt_min hδΩ (by positivity))
      have hrS : r ≤ δs := min_le_left _ _
      have hrΩ : r ≤ δΩ := (min_le_right _ _).trans (min_le_left _ _)
      have hrhalf : r ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
      obtain ⟨z, hzball, hzoutside⟩ := mem_closure_iff.mp hxext
        (Metric.ball x r) Metric.isOpen_ball (Metric.mem_ball_self hr)
      have hzΩ : z ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        hballΩ (Metric.ball_subset_ball hrΩ hzball)
      have hdistlt : dist x z < ε := by
        calc
          dist x z = dist z x := dist_comm _ _
          _ < r := Metric.mem_ball.mp hzball
          _ ≤ ε / 2 := hrhalf
          _ < ε := half_lt_self hε
      have hznot0 : z ∉ closure (D 0 : Set (EuclideanSpace ℝ (Fin n))) := by
        intro hz0
        have hdist := phase_dist_closures hsep z hz0 x hxDcl
        have hdist' : ε ≤ dist x z := by
          rw [dist_comm x z]
          exact hdist
        exact (not_lt_of_ge hdist') hdistlt
      have hznotB : z ∉ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
        rw [closure_union]
        intro hz
        exact hz.elim hznot0 hzoutside
      exact ⟨z, hballS (Metric.ball_subset_ball hrS hzball), ⟨hzΩ, hznotB⟩⟩
    have hxB : x ∈ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) :=
      closure_mono subset_union_right hxDcl
    have hxnotU : x ∉
        (Ω : Set (EuclideanSpace ℝ (Fin n))) \
          closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
      intro hxU
      exact hxU.2 hxB
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hxUcl, subset_closure hxnotU⟩

/-- A component frontier is contained in the union phase frontier. -/
theorem phase_frontier_inclusion_subset_union_helper {n : ℕ}
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hgap : ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y) :
    ∀ i, frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      frontier ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
  obtain ⟨ε, hε, hsep⟩ := hgap
  intro i
  fin_cases i
  · intro x hx
    change x ∈ frontier (D 0 : Set (EuclideanSpace ℝ (Fin n))) at hx
    have hx0cl : x ∈ closure (D 0 : Set (EuclideanSpace ℝ (Fin n))) :=
      frontier_subset_closure hx
    have hxnot0 : x ∉ (D 0 : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [(D 0).isOpen.frontier_eq] at hx
      exact hx.2
    have hxnot1 : x ∉ (D 1 : Set (EuclideanSpace ℝ (Fin n))) := by
      intro hx1
      have hdist := phase_dist_closures hsep x hx0cl x (subset_closure hx1)
      rw [dist_self] at hdist
      exact (not_le_of_gt hε) hdist
    have hxnotUnion : x ∉
        (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1 := by
      intro hu
      rcases hu with hu0 | hu1
      · exact hxnot0 hu0
      · exact hxnot1 hu1
    rw [frontier_eq_closure_inter_closure]
    exact ⟨closure_mono subset_union_left hx0cl, subset_closure hxnotUnion⟩
  · intro x hx
    change x ∈ frontier (D 1 : Set (EuclideanSpace ℝ (Fin n))) at hx
    have hx1cl : x ∈ closure (D 1 : Set (EuclideanSpace ℝ (Fin n))) :=
      frontier_subset_closure hx
    have hxnot1 : x ∉ (D 1 : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [(D 1).isOpen.frontier_eq] at hx
      exact hx.2
    have hxnot0 : x ∉ (D 0 : Set (EuclideanSpace ℝ (Fin n))) := by
      intro hx0
      have hdist := phase_dist_closures hsep x (subset_closure hx0) x hx1cl
      rw [dist_self] at hdist
      exact (not_le_of_gt hε) hdist
    have hxnotUnion : x ∉
        (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1 := by
      intro hu
      rcases hu with hu0 | hu1
      · exact hxnot0 hu0
      · exact hxnot1 hu1
    rw [frontier_eq_closure_inter_closure]
    exact ⟨closure_mono subset_union_right hx1cl, subset_closure hxnotUnion⟩

end PaperFormalization.Internal

end

