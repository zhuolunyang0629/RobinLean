module

public import PaperFormalization.Internal.Section7MainStatementsGeo

/-! # Theorem 1.2 (Section 7): Section7MainPathLift

Coordinates, norm and affine structure of the lift `t7Lift n t z` (PATH/BASE support). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology

namespace PaperFormalization.Internal

theorem section7_lift_add {n : ℕ} (a b : EuclideanSpace ℝ (Fin (n - 1))) (z w : ℝ) :
    t7Lift n a z + t7Lift n b w = t7Lift n (a + b) (z + w) := by
  ext j
  by_cases hj : (j : ℕ) < n - 1 <;> simp [hj]

theorem section7_lift_smul {n : ℕ} (c : ℝ) (a : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) :
    c • t7Lift n a z = t7Lift n (c • a) (c * z) := by
  ext j
  by_cases hj : (j : ℕ) < n - 1 <;> simp [hj]

theorem section7_lift_zero {n : ℕ} : t7Lift n 0 0 = 0 := by
  ext j
  by_cases hj : (j : ℕ) < n - 1 <;> simp [hj]

theorem section7_lift_norm_sq {n : ℕ} (hn : 2 ≤ n) (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) :
    ‖t7Lift n t z‖ ^ 2 = ‖t‖ ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  let f : ℕ → ℝ := fun j => if hj : j < n - 1 then t ⟨j, hj⟩ ^ 2 else z ^ 2
  have h1 : ∑ i : Fin n, t7Lift n t z i ^ 2 = ∑ j ∈ Finset.range n, f j := by
    rw [← Fin.sum_univ_eq_sum_range f n]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (j : ℕ) < n - 1 <;> simp [f, hj]
  have h2 : ∑ i : Fin (n - 1), t i ^ 2 = ∑ j ∈ Finset.range (n - 1), f j := by
    rw [← Fin.sum_univ_eq_sum_range f (n - 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, j.isLt]
  have h3 : ∑ j ∈ Finset.range n, f j = ∑ j ∈ Finset.range (n - 1 + 1), f j := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [h1, h2, h3, Finset.sum_range_succ]
  simp [f]
  

theorem section7_lift_norm {n : ℕ} (hn : 2 ≤ n) (a : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖t7Lift n a 0‖ = ‖a‖ := by
  have := section7_lift_norm_sq hn a 0
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simpa using this

theorem section7_lift_norm0 {n : ℕ} (hn : 2 ≤ n) (z : ℝ) : ‖t7Lift n 0 z‖ = |z| := by
  have := section7_lift_norm_sq hn 0 z
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs]
  simpa using this

theorem section7_eN_eq (n : ℕ) (hn : 2 ≤ n) : t7eN n hn = t7Lift n 0 1 := by
  ext j
  by_cases hj : (j : ℕ) < n - 1
  · have : j ≠ t7iN n hn := fun h => by simp [h] at hj
    simp [t7eN, hj, this]
  · have : j = t7iN n hn := by
      apply Fin.ext; have := j.isLt; show (j : ℕ) = n - 1; omega
    simp [t7eN, this]

theorem section7_lift_apply_i1 {n : ℕ} (hn : 2 ≤ n) (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) :
    t7Lift n t z (t7i1 n hn) = t (t7j1 n hn) := by
  have : (t7i1 n hn : ℕ) < n - 1 := by simp; omega
  simp [this]

theorem section7_lift_apply_iN {n : ℕ} (hn : 2 ≤ n) (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) :
    t7Lift n t z (t7iN n hn) = z := by
  simp [t7iN]

theorem section7_xp_lift {n : ℕ} (hn : 2 ≤ n) (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) :
    t7xp n hn (t7Lift n t z) = ‖t‖ := by
  show Real.sqrt (‖t7Lift n t z‖ ^ 2 - (t7Lift n t z) (t7iN n hn) ^ 2) = ‖t‖
  rw [section7_lift_apply_iN hn, section7_lift_norm_sq hn, add_sub_cancel_right,
    Real.sqrt_sq (norm_nonneg _)]

theorem section7_lift_sub {n : ℕ} (a b : EuclideanSpace ℝ (Fin (n - 1))) (z w : ℝ) :
    t7Lift n a z - t7Lift n b w = t7Lift n (a - b) (z - w) := by
  ext j
  by_cases hj : (j : ℕ) < n - 1 <;> simp [hj]

theorem section7_lift_sub_norm_sq {n : ℕ} (hn : 2 ≤ n) (s : EuclideanSpace ℝ (Fin (n - 1))) (w a : ℝ) :
    ‖t7Lift n s w - a • t7eN n hn‖ ^ 2 = ‖s‖ ^ 2 + (w - a) ^ 2 := by
  rw [section7_eN_eq, section7_lift_smul, section7_lift_sub, section7_lift_norm_sq hn]
  simp

theorem section7_lift_affine {n : ℕ} (a b : EuclideanSpace ℝ (Fin (n - 1))) (z w τ : ℝ) :
    t7Lift n a z + τ • t7Lift n b w = t7Lift n (a + τ • b) (z + τ * w) := by
  rw [section7_lift_smul, section7_lift_add]

end PaperFormalization.Internal

end
