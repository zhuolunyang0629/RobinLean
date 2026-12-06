module

public import PaperFormalization.Internal.Section8BondLift
public import PaperFormalization.Frozen.Section3Graph
public import Mathlib.Topology.Algebra.Group.Basic

/-! # Section 8 bonding: face geometry

The face of `∂Dᵢ` above `t` is the translate by `a + c e` of the point `Q⁻¹(t, hᵢ t)` of `∂Bᵢ`. -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- The frontier of a translate of `B` is the translate of the frontier. -/
theorem section8_bond_frontier_translate {n : ℕ} (a w : EuclideanSpace ℝ (Fin n))
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    frontier ((fun x => a + x + w) '' B) = (fun x => a + x + w) '' frontier B := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) => a + x + w) = fun x => x + (a + w) := by
    funext x; abel
  rw [hfun]
  exact ((Homeomorph.addRight (a + w)).image_frontier B).symm

/-- A point of `∂Dᵢ` is a translate of a point of `∂Bᵢ`. -/
theorem section8_bond_frontier_point {n : ℕ} (a w : EuclideanSpace ℝ (Fin n))
    (B D : Set (EuclideanSpace ℝ (Fin n))) (hD : D = (fun x => a + x + w) '' B)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier D) :
    ∃ y ∈ frontier B, x = a + y + w := by
  rw [hD, section8_bond_frontier_translate] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, hy, rfl⟩

theorem section8_bond_translate_mem {n : ℕ} (a w : EuclideanSpace ℝ (Fin n))
    (B D : Set (EuclideanSpace ℝ (Fin n))) (hD : D = (fun x => a + x + w) '' B)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ frontier B) : a + y + w ∈ frontier D := by
  rw [hD, section8_bond_frontier_translate]
  exact ⟨y, hy, rfl⟩

/-- The lifted point of a graph lies on the face `section3Graph 0 Q 0 R h i`. -/
theorem section8_bond_lift_mem_graph {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (i : Fin 2)
    {t : EuclideanSpace ℝ (Fin (n - 1))} (ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R) :
    section8BondLift Q (h i) t ∈ PaperFormalization.Section3.section3Graph 0 Q 0 R h i := by
  refine ⟨?_, ?_⟩
  · simpa [section8BondLift] using ht
  · by_cases hi : i = 0 <;> simp [section8BondLift, hi]

/-- The face point above `t` is the translate of the lifted point. -/
theorem section8_bond_face_point {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (a : EuclideanSpace ℝ (Fin n)) (c : ℝ) (h : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (t : EuclideanSpace ℝ (Fin (n - 1))) :
    a + Q.symm (WithLp.toLp 2 (t, c + h t)) = a + section8BondLift Q h t +
      c • Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) := by
  rw [add_assoc, section8BondLift, ← map_smul, ← map_add]
  congr 2
  apply WithLp.ofLp_injective 2
  ext <;> simp [add_comm]

theorem section8_bond_lift_zero {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (h0 : h 0 = 0) :
    section8BondLift Q h 0 = 0 := by
  have : (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), h 0) :
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) = 0 := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [h0]
  rw [section8BondLift, this, map_zero]

end PaperFormalization.Internal

end
