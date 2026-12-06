module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem section5_qg_closure_dist (A B : Set E) (ε : ℝ) (h : ∀ x ∈ A, ∀ y ∈ B, ε ≤ dist x y) :
    ∀ x ∈ closure A, ∀ y ∈ closure B, ε ≤ dist x y := by
  have h1 : closure A ⊆ {x | ∀ y ∈ B, ε ≤ dist x y} := by
    refine closure_minimal (fun x hx y hy => h x hx y hy : A ⊆ {x | ∀ y ∈ B, ε ≤ dist x y}) ?_
    have : {x : E | ∀ y ∈ B, ε ≤ dist x y} = ⋂ y ∈ B, {x | ε ≤ dist x y} := by ext; simp
    rw [this]
    exact isClosed_biInter fun y _ => isClosed_le continuous_const (continuous_id.dist continuous_const)
  intro x hx y hy
  have h2 : closure B ⊆ {y | ε ≤ dist x y} := by
    refine closure_minimal (fun y hy => h1 hx y hy : B ⊆ {y | ε ≤ dist x y}) ?_
    exact isClosed_le continuous_const (continuous_const.dist continuous_id)
  exact h2 hy

theorem section5_qg_segment_frontier (D : Set E) (hD : IsOpen D) {x y : E} (hx : x ∉ D)
    (hy : y ∈ D) : ∃ x₀ ∈ segment ℝ x y, x₀ ∈ frontier D := by
  by_contra hcon
  have hcon' : ∀ z ∈ segment ℝ x y, z ∉ frontier D := fun z hz hf => hcon ⟨z, hz, hf⟩
  have hS : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
  have hsub : segment ℝ x y ⊆ D ∪ (closure D)ᶜ := by
    intro z hz
    by_cases hzD : z ∈ D
    · exact Or.inl hzD
    · right
      intro hzc
      apply hcon' z hz
      rw [frontier, hD.interior_eq]
      exact ⟨hzc, hzD⟩
  have := hS.subset_left_of_subset_union hD isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hsub ⟨y, right_mem_segment ℝ x y, hy⟩
  exact hx (this (left_mem_segment ℝ x y))

theorem section5_qg_ball_subset (Ω : Set E) (hΩ : IsOpen Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω) {r : ℝ}
    (hr0 : 0 < r) (hr : ∀ y ∈ frontier Ω, r ≤ dist x₀ y) : Metric.ball x₀ r ⊆ Ω := by
  have hsub : Metric.ball x₀ r ⊆ Ω ∪ (closure Ω)ᶜ := by
    intro z hz
    by_cases hzΩ : z ∈ Ω
    · exact Or.inl hzΩ
    · right
      intro hzc
      have hf : z ∈ frontier Ω := by rw [frontier, hΩ.interior_eq]; exact ⟨hzc, hzΩ⟩
      have := hr z hf
      rw [Metric.mem_ball, dist_comm] at hz
      linarith
  exact Metric.isPreconnected_ball.subset_left_of_subset_union hΩ isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hsub ⟨x₀, Metric.mem_ball_self hr0, hx₀⟩

end PaperFormalization.Internal
