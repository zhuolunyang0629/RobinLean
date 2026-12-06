module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder

/-! # Nonexpansive coordinate deletion -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

/-- Orthogonal deletion of one coordinate, written as a continuous linear map. -/
@[expose] noncomputable def gt836_normalProjection (n : ℕ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ _ -
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j).smulRight (PiLp.single 2 j (1 : ℝ))

/-- Coordinate formula for tangential projection. -/
theorem gt836_normalProjection_apply (n : ℕ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gt836_normalProjection n j x i = if i = j then 0 else x i := by
  by_cases hi : i = j
  · subst i
    simp [gt836_normalProjection]
  · simp [gt836_normalProjection, hi]

/-- Tangential projection cannot increase the Euclidean norm. -/
theorem gt836_normalProjection_norm_le (n : ℕ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ‖gt836_normalProjection n j x‖ ≤ ‖x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _hi
  rw [gt836_normalProjection_apply]
  split_ifs
  · simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_nonneg ‖x i‖
  · exact le_rfl

/-- Tangential projection is nonexpansive. -/
theorem gt836_normalProjection_lipschitz (n : ℕ) (j : Fin n) :
    LipschitzWith 1 (gt836_normalProjection n j) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
  exact gt836_normalProjection_norm_le n j (x - y)

/-- Projection fixes every point on the normal-coordinate plane. -/
theorem gt836_normalProjection_eq_self (n : ℕ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x j = 0) :
    gt836_normalProjection n j x = x := by
  simp only [gt836_normalProjection, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, hx, zero_smul, sub_zero]

end PaperFormalization.Internal

end
