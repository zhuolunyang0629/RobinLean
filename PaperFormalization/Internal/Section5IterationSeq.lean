module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

theorem section5_iteration_seq_bound (y : ℕ → ℝ) (A c u v t : ℝ) (hy0 : y 0 ≤ A)
    (hynn : ∀ k, 0 ≤ y k) (hA : 0 ≤ A) (hc : 0 ≤ c) (hu0 : 0 ≤ u) (hu : u ≤ 1)
    (hv0 : 0 ≤ v) (hv : v ≤ 1) (ht1 : t < 1) (hcase : u ≤ t ∨ v ≤ t)
    (hrec : ∀ k : ℕ, y (k + 1) ≤ u * y k + c * v ^ k) (k : ℕ) :
    y k ≤ A + c / (1 - t) := by
  have ht0 : 0 ≤ t := by rcases hcase with h | h <;> linarith
  have h1t : 0 < 1 - t := by linarith
  set D := c / (1 - t) with hDdef
  have hD : 0 ≤ D := div_nonneg hc h1t.le
  have hcD : c = D * (1 - t) := by rw [hDdef]; field_simp
  rcases hcase with hut | hvt
  · induction k with
    | zero => simpa using add_le_add hy0 hD
    | succ k ih =>
      have hvk : v ^ k ≤ 1 := pow_le_one₀ hv0 hv
      have h1 : c * v ^ k ≤ c := mul_le_of_le_one_right hc hvk
      have h2 := hrec k
      have h3 : u * y k ≤ u * (A + D) := mul_le_mul_of_nonneg_left ih hu0
      nlinarith [mul_le_mul_of_nonneg_right hu hA, mul_le_mul_of_nonneg_right hut hD]
  · have key : ∀ k : ℕ, y k ≤ A + D * (1 - v ^ k) := by
      intro k
      induction k with
      | zero => simpa using hy0
      | succ k ih =>
        have hvk0 : 0 ≤ v ^ k := pow_nonneg hv0 k
        have h2 := hrec k
        have h3 : u * y k ≤ y k := mul_le_of_le_one_left (hynn k) hu
        have h4 : v ^ (k + 1) ≤ t * v ^ k := by
          rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_right hvt hvk0
        have h5 : c * v ^ k = D * (1 - t) * v ^ k := by rw [hcD]
        nlinarith [mul_le_mul_of_nonneg_left h4 hD]
    have := key k
    have hvk0 : 0 ≤ v ^ k := pow_nonneg hv0 k
    nlinarith [mul_nonneg hD hvk0]

theorem section5_iteration_inv_rpow_le (R₀ m : ℝ) (hR₀ : 0 < R₀) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (R₀ ^ m)⁻¹ ≤ max 1 R₀⁻¹ := by
  rcases le_total 1 R₀ with h | h
  · have : 1 ≤ R₀ ^ m := Real.one_le_rpow h hm0
    exact (inv_le_one_of_one_le₀ this).trans (le_max_left _ _)
  · have h1 : R₀ ^ (1 : ℝ) ≤ R₀ ^ m :=
      Real.rpow_le_rpow_of_exponent_ge hR₀ h hm1
    rw [Real.rpow_one] at h1
    exact (inv_anti₀ hR₀ h1).trans (le_max_right _ _)

end PaperFormalization.Internal
