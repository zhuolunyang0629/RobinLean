module

public import PaperFormalization.Internal.Section2PhaseGeometry
public import Mathlib.Topology.Closure
import PaperFormalization.Internal.Section2PhaseGeometryLemmas
import PaperFormalization.Internal.OrthonormalEpigraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Frontier and closure facts for the Section 2 phases -/

set_option autoImplicit false

public section

open Set

namespace PaperFormalization.Internal

/-- Every Lipschitz boundary point is approached by points outside the closure. -/
theorem phase_boundary_exterior_accumulation {n : ℕ}
    (D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hD : Geometry.has_lipschitz_boundary D) :
    ∀ x, x ∈ frontier (D : Set (EuclideanSpace ℝ (Fin n))) →
      x ∈ closure ((closure (D : Set (EuclideanSpace ℝ (Fin n))))ᶜ) := by
  intro x hx
  apply mem_closure_iff.mpr
  intro s hs hxs
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hs x hxs
  obtain ⟨r, hr, Q, φ, hφ0, K, hφ, hchart⟩ := hD x hx
  let q := min δ r
  have hq : 0 < q := lt_min hδ hr
  let t : ℝ := -(q / 2)
  let z := x + Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), t))
  have htn : t < 0 := by
    dsimp [t]
    linarith
  have htabs : |t| < r := by
    dsimp [t]
    rw [abs_neg, abs_of_pos (half_pos hq)]
    exact (half_lt_self hq).trans_le (min_le_right δ r)
  have htdelta : |t| < δ := by
    dsimp [t]
    rw [abs_neg, abs_of_pos (half_pos hq)]
    exact (half_lt_self hq).trans_le (min_le_left δ r)
  have hzero : ‖(0 : EuclideanSpace ℝ (Fin (n - 1)))‖ < r := by
    simpa using hr
  have hdist : dist z x ≤ |t| := by
    dsimp [z]
    simpa only [norm_zero, zero_add] using phase_cylinder_dist x Q 0 t
  have hzball : z ∈ Metric.ball x δ := by
    apply Metric.mem_ball.mpr
    exact hdist.trans_lt htdelta
  have hzD : z ∉ (D : Set (EuclideanSpace ℝ (Fin n))) := by
    intro hz
    have hz' := (hchart 0 t hzero htabs).mp hz
    rw [hφ0] at hz'
    linarith
  have hzfront : z ∉ frontier (D : Set (EuclideanSpace ℝ (Fin n))) := by
    intro hz
    have hiff := mem_frontier_iff_eq_of_orthonormal_local_strict_epigraph
      x Q hφ.continuousOn hchart hzero htabs
    have heq : φ 0 = t := hiff.mp (by simpa only [z] using hz)
    rw [hφ0] at heq
    linarith
  have hzclosure : z ∉ closure (D : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [closure_eq_self_union_frontier]
    simp only [mem_union, not_or]
    exact ⟨hzD, hzfront⟩
  exact ⟨z, hball hzball, hzclosure⟩

/-- Clearance keeps the closures of the inclusions inside the outer domain. -/
theorem phase_closure_inclusion_helper
    (n : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y) :
    ∀ i, closure (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω := by
  obtain ⟨ρ, hρ, hclear⟩ := hclearance
  intro i x hx
  by_contra hxΩ
  have hxclΩ : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    closure_mono (hD_inside i) hx
  have hxfront : x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [Ω.isOpen.frontier_eq]
    exact ⟨hxclΩ, hxΩ⟩
  have hxunion : x ∈ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
    fin_cases i
    · exact closure_mono subset_union_left hx
    · exact closure_mono subset_union_right hx
  have hdist := phase_dist_closures hclear x hxunion x (subset_closure hxfront)
  rw [dist_self] at hdist
  exact (not_le_of_gt hρ) hdist

/-- The outer frontier is retained after removing the cleared inclusions. -/
theorem phase_frontier_outer_subset_helper {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y) :
    frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆
      frontier ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) := by
  obtain ⟨ρ, hρ, hclear⟩ := hclearance
  intro y hy
  have hyfront : y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) := hy
  have hyΩcl : y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    frontier_subset_closure hyfront
  have hyNotΩ : y ∉ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [Ω.isOpen.frontier_eq] at hy
    exact hy.2
  have hyUcl : y ∈ closure
      ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) := by
    apply mem_closure_iff.mpr
    intro s hs hys
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hs y hys
    let r := min δ ρ
    have hr : 0 < r := lt_min hδ hρ
    obtain ⟨z, hzball, hzΩ⟩ := mem_closure_iff.mp hyΩcl
      (Metric.ball y r) Metric.isOpen_ball (Metric.mem_ball_self hr)
    have hzB : z ∉ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
      intro hzB
      have hdist := phase_dist_closures hclear z hzB y (subset_closure hyfront)
      have hlt : dist z y < ρ := by
        calc
          dist z y < r := Metric.mem_ball.mp hzball
          _ ≤ ρ := min_le_right δ ρ
      exact (not_le_of_gt hlt) hdist
    exact ⟨z, hball (Metric.ball_subset_ball (min_le_left δ ρ) hzball),
      ⟨hzΩ, hzB⟩⟩
  have hyNotU : y ∉
      (Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
    intro hyU
    exact hyNotΩ hyU.1
  rw [frontier_eq_closure_inter_closure]
  exact ⟨hyUcl, subset_closure hyNotU⟩

/-- The outer phase boundary lies in the union of the three component frontiers. -/
theorem phase_outer_phase_subset_helper {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
    frontier ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) ⊆
      frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ∪
        (frontier (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪
          frontier (D 1 : Set (EuclideanSpace ℝ (Fin n)))) := by
  intro x hx
  change x ∈ frontier
    ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
      (closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))ᶜ) at hx
  rcases frontier_inter_subset
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))ᶜ hx with hxΩ | hxB
  · exact Or.inl hxΩ.1
  · have hxclosureB : x ∈ frontier
        (closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) := by
      rw [frontier_compl] at hxB
      exact hxB.2
    have hxBfront : x ∈ frontier ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) :=
      frontier_closure_subset hxclosureB
    rcases frontier_union_subset
      (D 0 : Set (EuclideanSpace ℝ (Fin n)))
      (D 1 : Set (EuclideanSpace ℝ (Fin n))) hxBfront with hx0 | hx1
    · exact Or.inr (Or.inl hx0.1)
    · exact Or.inr (Or.inr hx1.2)

/-- The frontiers of two separated inclusions are disjoint. -/
theorem phase_closure_inclusions_disjoint_helper {n : ℕ}
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hgap : ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y) :
    Disjoint (closure (D 0 : Set (EuclideanSpace ℝ (Fin n))))
      (closure (D 1 : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨ε, hε, hsep⟩ := hgap
  rw [Set.disjoint_left]
  intro x hx0 hx1
  have hdist := phase_dist_closures hsep x hx0 x hx1
  rw [dist_self] at hdist
  exact (not_le_of_gt hε) hdist

/-- Separation from the outer frontier follows from clearance. -/
theorem phase_frontiers_outer_disjoint_helper {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hinside : ∀ i, closure (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω) :
    Disjoint (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (frontier (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪
        frontier (D 1 : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [Set.disjoint_left]
  intro x hxΩ hfront
  have hxNotΩ : x ∉ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [Ω.isOpen.frontier_eq] at hxΩ
    exact hxΩ.2
  rcases hfront with hx0 | hx1
  · exact hxNotΩ (hinside 0 (frontier_subset_closure hx0))
  · exact hxNotΩ (hinside 1 (frontier_subset_closure hx1))

end PaperFormalization.Internal

end

