module

public import PaperFormalization.Frozen.LipschitzBoundary
import PaperFormalization.Internal.OrthonormalEpigraph
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic.Linarith

/-!
# Local operations on Lipschitz boundaries

Charts transfer across local equality and reflect across their graph. Disjoint
frontiers then permit unions and intersections, while distance lower bounds
extend to closures to verify the required separation.
-/

set_option autoImplicit false

public section

open Set

namespace PaperFormalization.Internal

/-- The displacement in an orthonormal cylinder is bounded by the sum of its coordinate norms. -/
theorem phase_cylinder_dist {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (Q : E ≃ₗᵢ[ℝ] WithLp 2 (X × ℝ)) (y : X) (t : ℝ) :
    dist (x + Q.symm (WithLp.toLp 2 (y, t))) x ≤ ‖y‖ + |t| := by
  rw [dist_eq_norm, add_sub_cancel_left, Q.symm.norm_map]
  have hp : WithLp.toLp 2 (y, t) =
      WithLp.toLp 2 (y, (0 : ℝ)) + WithLp.toLp 2 ((0 : X), t) := by
    apply WithLp.ofLp_injective 2
    change (y, t) = (y, (0 : ℝ)) + ((0 : X), t)
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  rw [hp]
  simpa only [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, Real.norm_eq_abs] using
    norm_add_le (WithLp.toLp 2 (y, (0 : ℝ))) (WithLp.toLp 2 ((0 : X), t))

/-- Boundary charts transfer from open sets agreeing on a neighborhood of each frontier point. -/
theorem phase_boundary_of_local_models {n : ℕ}
    (A : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (h : ∀ x ∈ frontier (A : Set (EuclideanSpace ℝ (Fin n))),
      ∃ B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)),
        Geometry.has_lipschitz_boundary B ∧ x ∈ frontier (B : Set (EuclideanSpace ℝ (Fin n))) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ z, dist z x < δ → (z ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ↔ z ∈ (B : Set (EuclideanSpace ℝ (Fin n))))) :
    Geometry.has_lipschitz_boundary A := by
  intro x hx
  obtain ⟨B, hB, hxB, δ, hδ, heq⟩ := h x hx
  obtain ⟨r, hr, Q, φ, hφ0, K, hφ, hchart⟩ := hB x hxB
  let s := min r (δ / 3)
  have hs : 0 < s := lt_min hr (div_pos hδ (by norm_num))
  have hsr : s ≤ r := min_le_left _ _
  have hsδ : s ≤ δ / 3 := min_le_right _ _
  refine ⟨s, hs, Q, φ, hφ0, K, hφ.mono (Metric.ball_subset_ball hsr), ?_⟩
  intro y t hy ht
  have hd : dist (x + Q.symm (WithLp.toLp 2 (y, t))) x < δ := by
    have := phase_cylinder_dist x Q y t
    linarith only [this, hy, ht, hsδ, hδ]
  exact (heq _ hd).trans (hchart y t (hy.trans_le hsr) (ht.trans_le hsr))

/-- Reflection of the vertical coordinate gives charts for the exterior of the closure. -/
theorem phase_boundary_exterior {n : ℕ}
    (D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hD : Geometry.has_lipschitz_boundary D) :
    Geometry.has_lipschitz_boundary
      (⟨(closure (D : Set (EuclideanSpace ℝ (Fin n))))ᶜ, isClosed_closure.isOpen_compl⟩) := by
  intro x hx
  have hxD : x ∈ frontier (D : Set (EuclideanSpace ℝ (Fin n))) := by
    change x ∈ frontier ((closure (D : Set (EuclideanSpace ℝ (Fin n))))ᶜ) at hx
    rw [frontier_compl] at hx
    exact frontier_closure_subset hx
  obtain ⟨r, hr, Q, φ, hφ0, K, hφ, hchart⟩ := hD x hxD
  let R := (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n - 1)))).withLpProdCongr
    2 (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)
  refine ⟨r, hr, Q.trans R, (fun y => -φ y), ?_, K, hφ.neg, ?_⟩
  · change -φ 0 = 0
    rw [hφ0, neg_zero]
  · intro y t hy ht
    have hR : (Q.trans R).symm (WithLp.toLp 2 (y, t)) =
        Q.symm (WithLp.toLp 2 (y, -t)) := rfl
    change x + (Q.trans R).symm (WithLp.toLp 2 (y, t)) ∉ closure (D : Set (EuclideanSpace ℝ (Fin n))) ↔ _
    rw [hR]
    have hclosure : x + Q.symm (WithLp.toLp 2 (y, -t)) ∈ closure (D : Set (EuclideanSpace ℝ (Fin n))) ↔
        φ y ≤ -t := by
      rw [closure_eq_self_union_frontier, mem_union]
      rw [hchart y (-t) hy (by simpa only [abs_neg] using ht)]
      rw [mem_frontier_iff_eq_of_orthonormal_local_strict_epigraph x Q hφ.continuousOn
        hchart hy (by simpa only [abs_neg] using ht)]
      exact ⟨fun h => h.elim le_of_lt le_of_eq, lt_or_eq_of_le⟩
    rw [hclosure]
    constructor <;> intro h <;> linarith only [h]

/-- A distance lower bound persists on both closures. -/
theorem phase_dist_closures {E : Type*} [PseudoMetricSpace E]
    {A B : Set E} {ε : ℝ} (h : ∀ x ∈ A, ∀ y ∈ B, ε ≤ dist x y) :
    ∀ x ∈ closure A, ∀ y ∈ closure B, ε ≤ dist x y := by
  have hleft : ∀ x ∈ closure A, ∀ y ∈ B, ε ≤ dist x y := by
    intro x hx y hy
    exact closure_minimal (fun z hz => h z hz y hy)
      (isClosed_le continuous_const (continuous_id.dist continuous_const)) hx
  intro x hx y hy
  exact closure_minimal (fun z hz => hleft x hx z hz)
    (isClosed_le continuous_const (continuous_const.dist continuous_id)) hy

/-- Open sets with disjoint frontiers retain their boundary charts on intersection. -/
theorem phase_boundary_inter {n : ℕ}
    (A B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hA : Geometry.has_lipschitz_boundary A) (hB : Geometry.has_lipschitz_boundary B)
    (hd : Disjoint (frontier (A : Set (EuclideanSpace ℝ (Fin n))))
      (frontier (B : Set (EuclideanSpace ℝ (Fin n))))) :
    Geometry.has_lipschitz_boundary (A ⊓ B) := by
  apply phase_boundary_of_local_models
  intro x hx
  change x ∈ frontier ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ (B : Set (EuclideanSpace ℝ (Fin n)))) at hx
  rcases frontier_inter_subset (A : Set (EuclideanSpace ℝ (Fin n))) (B : Set (EuclideanSpace ℝ (Fin n))) hx with hx | hx
  · have hxB : x ∈ (B : Set (EuclideanSpace ℝ (Fin n))) := by
      by_contra hn
      have hfront : x ∈ frontier (B : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [B.isOpen.frontier_eq]
        exact ⟨hx.2, hn⟩
      exact Set.disjoint_left.mp hd hx.1 hfront
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp B.isOpen x hxB
    refine ⟨A, hA, hx.1, δ, hδ, ?_⟩
    intro z hz
    have hzB := hball (Metric.mem_ball.mpr hz)
    change (z ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∧ z ∈ (B : Set (EuclideanSpace ℝ (Fin n)))) ↔ z ∈ (A : Set (EuclideanSpace ℝ (Fin n)))
    exact ⟨And.left, fun hzA => ⟨hzA, hzB⟩⟩
  · have hxA : x ∈ (A : Set (EuclideanSpace ℝ (Fin n))) := by
      by_contra hn
      have hfront : x ∈ frontier (A : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [A.isOpen.frontier_eq]
        exact ⟨hx.1, hn⟩
      exact Set.disjoint_left.mp hd hfront hx.2
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp A.isOpen x hxA
    refine ⟨B, hB, hx.2, δ, hδ, ?_⟩
    intro z hz
    have hzA := hball (Metric.mem_ball.mpr hz)
    change (z ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∧ z ∈ (B : Set (EuclideanSpace ℝ (Fin n)))) ↔ z ∈ (B : Set (EuclideanSpace ℝ (Fin n)))
    exact ⟨And.right, fun hzB => ⟨hzA, hzB⟩⟩

/-- Open sets with disjoint frontiers retain their boundary charts on union. -/
theorem phase_boundary_union {n : ℕ}
    (A B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hA : Geometry.has_lipschitz_boundary A) (hB : Geometry.has_lipschitz_boundary B)
    (hd : Disjoint (frontier (A : Set (EuclideanSpace ℝ (Fin n))))
      (frontier (B : Set (EuclideanSpace ℝ (Fin n))))) :
    Geometry.has_lipschitz_boundary (A ⊔ B) := by
  apply phase_boundary_of_local_models
  intro x hx
  change x ∈ frontier ((A : Set (EuclideanSpace ℝ (Fin n))) ∪ (B : Set (EuclideanSpace ℝ (Fin n)))) at hx
  rcases frontier_union_subset (A : Set (EuclideanSpace ℝ (Fin n))) (B : Set (EuclideanSpace ℝ (Fin n))) hx with hx | hx
  · have hxB : x ∈ (closure (B : Set (EuclideanSpace ℝ (Fin n))))ᶜ := by
      intro hcl
      have hfront : x ∈ frontier (B : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [frontier_eq_closure_inter_closure]
        exact ⟨hcl, hx.2⟩
      exact Set.disjoint_left.mp hd hx.1 hfront
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hxB
    refine ⟨A, hA, hx.1, δ, hδ, ?_⟩
    intro z hz
    have hzB : z ∉ (B : Set (EuclideanSpace ℝ (Fin n))) := fun h => hball (Metric.mem_ball.mpr hz) (subset_closure h)
    change (z ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∨ z ∈ (B : Set (EuclideanSpace ℝ (Fin n)))) ↔ z ∈ (A : Set (EuclideanSpace ℝ (Fin n)))
    exact ⟨fun h => h.resolve_right hzB, Or.inl⟩
  · have hxA : x ∈ (closure (A : Set (EuclideanSpace ℝ (Fin n))))ᶜ := by
      intro hcl
      have hfront : x ∈ frontier (A : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [frontier_eq_closure_inter_closure]
        exact ⟨hcl, hx.1⟩
      exact Set.disjoint_left.mp hd hfront hx.2
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hxA
    refine ⟨B, hB, hx.2, δ, hδ, ?_⟩
    intro z hz
    have hzA : z ∉ (A : Set (EuclideanSpace ℝ (Fin n))) := fun h => hball (Metric.mem_ball.mpr hz) (subset_closure h)
    change (z ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∨ z ∈ (B : Set (EuclideanSpace ℝ (Fin n)))) ↔ z ∈ (B : Set (EuclideanSpace ℝ (Fin n)))
    exact ⟨fun h => h.resolve_left hzA, Or.inr⟩

end PaperFormalization.Internal

end
