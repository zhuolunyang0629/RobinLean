module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Superlinear level-set iteration with an explicit threshold -/

set_option autoImplicit false

public section
open Filter
open scoped Topology
namespace PaperFormalization.Internal

/-- Geometric majorant for the superlinear level-set recurrence. -/
theorem section5_linfty_iteration_bound
    (y : ℕ → ℝ) (A b δ K q : ℝ)
    (hy : ∀ k, 0 ≤ y k) (hA : 0 ≤ A) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hK : 0 < K) (hq : 0 < q)
    (hscale : A * K ^ δ ≤ q) (hdecay : b * q ^ δ ≤ 1)
    (hinit : y 0 ≤ K)
    (hrec : ∀ k, y (k + 1) ≤ A * b ^ k * (y k) ^ (1 + δ)) :
    ∀ k, y k ≤ K * q ^ k := by
  intro k
  induction k with
  | zero => simpa only [pow_zero, mul_one] using hinit
  | succ k ih =>
    have hqp : 0 < q ^ k := pow_pos hq k
    have hsplit : (K * q ^ k) ^ (1 + δ) =
        (K * q ^ k) * (K ^ δ * (q ^ δ) ^ k) := by
      rw [Real.rpow_add (mul_pos hK hqp), Real.rpow_one,
        Real.mul_rpow hK.le hqp.le, ← Real.rpow_pow_comm hq.le δ k]
    calc
      y (k + 1) ≤ A * b ^ k * (y k) ^ (1 + δ) := hrec k
      _ ≤ A * b ^ k * (K * q ^ k) ^ (1 + δ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hy k) ih (by linarith only [hδ]))
          (mul_nonneg hA (pow_nonneg hb k))
      _ = (A * K ^ δ) * (b * q ^ δ) ^ k * (K * q ^ k) := by
        rw [hsplit, mul_pow]
        ring
      _ ≤ q * 1 * (K * q ^ k) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hK.le hqp.le)
        exact mul_le_mul hscale (pow_le_one₀ (mul_nonneg hb (Real.rpow_nonneg hq.le _))
          hdecay) (pow_nonneg (mul_nonneg hb (Real.rpow_nonneg hq.le _)) k) hq.le
      _ = K * q ^ (k + 1) := by rw [pow_succ]; ring

/-- A geometric majorant from the level-set recurrence forces convergence to zero. -/
theorem section5_linfty_iteration_tendsto_zero
    (y : ℕ → ℝ) (A b δ K q : ℝ)
    (hy : ∀ k, 0 ≤ y k) (hA : 0 ≤ A) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hK : 0 < K) (hq : 0 < q) (hq1 : q < 1)
    (hscale : A * K ^ δ ≤ q) (hdecay : b * q ^ δ ≤ 1)
    (hinit : y 0 ≤ K)
    (hrec : ∀ k, y (k + 1) ≤ A * b ^ k * (y k) ^ (1 + δ)) :
    Tendsto y atTop (𝓝 0) := by
  have hmajor := section5_linfty_iteration_bound y A b δ K q hy hA hb hδ hK hq
    hscale hdecay hinit hrec
  have ht : Tendsto (fun k : ℕ => K * q ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).const_mul K
  exact squeeze_zero hy hmajor ht

/-- The explicit Stampacchia threshold and ratio meet the majorant constraints. -/
theorem section5_linfty_iteration_threshold
    (A b δ : ℝ) (hA : 0 < A) (hb : 1 < b) (hδ : 0 < δ) :
    let q := b ^ (-1 / δ)
    let K := A ^ (-1 / δ) * b ^ (-1 / δ ^ 2)
    0 < K ∧ 0 < q ∧ q < 1 ∧ A * K ^ δ = q ∧ b * q ^ δ = 1 := by
  let q := b ^ (-1 / δ)
  let K := A ^ (-1 / δ) * b ^ (-1 / δ ^ 2)
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hb0 _)
  have hq : 0 < q := Real.rpow_pos_of_pos hb0 _
  have hq1 : q < 1 := by
    dsimp [q]
    exact Real.rpow_lt_one_of_one_lt_of_neg hb (div_neg_of_neg_of_pos (by norm_num) hδ)
  have hpowq : q ^ δ = b⁻¹ := by
    dsimp [q]
    rw [← Real.rpow_mul hb0.le]
    have hid : (-1 / δ) * δ = -1 := by field_simp
    rw [hid, Real.rpow_neg_one]
  have hpowK : K ^ δ = A⁻¹ * q := by
    dsimp [K]
    rw [Real.mul_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hb0.le _),
      ← Real.rpow_mul hA.le, ← Real.rpow_mul hb0.le]
    have hid₁ : (-1 / δ) * δ = -1 := by field_simp
    have hid₂ : (-1 / δ ^ 2) * δ = -1 / δ := by field_simp
    rw [hid₁, hid₂, Real.rpow_neg_one]
  refine ⟨hK, hq, hq1, ?_, ?_⟩
  · rw [hpowK, ← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
  · rw [hpowq, mul_inv_cancel₀ hb0.ne']

end PaperFormalization.Internal

end
