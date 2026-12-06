import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

namespace PaperFormalization

theorem alpha_pos_and_lt_one_iff
    (n : ℕ) (hn : 2 ≤ n)
    (γ μ : ℝ) (hγ : 0 < γ) (hμ : 0 < μ) :
    let α : ℝ :=
      (-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 +
          4 * ((n : ℝ) - 2 + 2 / (μ * γ)))) / 2
    0 < α ∧ (α < 1 ↔ 1 / μ < γ) := by
  dsimp only
  have hnR : (2 : ℝ) ≤ (n : ℝ) := (Nat.cast_le (α := ℝ)).2 hn
  have hprod : 0 < μ * γ := mul_pos hμ hγ
  have hfrac : 0 < (2 : ℝ) / (μ * γ) := div_pos (by norm_num) hprod
  have hbase : 0 ≤ (n : ℝ) - 1 := by linarith only [hnR]
  have hterm : 0 < (n : ℝ) - 2 + 2 / (μ * γ) :=
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr hnR) hfrac
  have hsqrt : (n : ℝ) - 1 <
      Real.sqrt (((n : ℝ) - 1) ^ 2 +
        4 * ((n : ℝ) - 2 + 2 / (μ * γ))) :=
    (Real.lt_sqrt hbase).2
      (lt_add_of_pos_right _ (mul_pos (by norm_num) hterm))
  constructor
  · exact div_pos (by linarith only [hsqrt]) (by norm_num)
  · have hupper : 0 < (n : ℝ) + 1 := by linarith only [hnR]
    have hidentity :
        ((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ)) =
          ((n : ℝ) + 1) ^ 2 + 4 * (2 / (μ * γ) - 2) := by
      ring
    calc
      (-((n : ℝ) - 1) +
          Real.sqrt (((n : ℝ) - 1) ^ 2 +
            4 * ((n : ℝ) - 2 + 2 / (μ * γ)))) / 2 < 1 ↔
          Real.sqrt (((n : ℝ) - 1) ^ 2 +
            4 * ((n : ℝ) - 2 + 2 / (μ * γ))) < (n : ℝ) + 1 := by
        rw [div_lt_iff₀ (show (0 : ℝ) < 2 by norm_num)]
        constructor <;> intro h <;> linarith only [h]
      _ ↔ ((n : ℝ) - 1) ^ 2 +
          4 * ((n : ℝ) - 2 + 2 / (μ * γ)) < ((n : ℝ) + 1) ^ 2 :=
        Real.sqrt_lt' hupper
      _ ↔ 2 / (μ * γ) < (2 : ℝ) := by
        rw [hidentity]
        constructor <;> intro h <;> linarith only [h]
      _ ↔ 1 < μ * γ := by
        rw [div_lt_iff₀ hprod]
        constructor <;> intro h <;> linarith only [h]
      _ ↔ 1 / μ < γ := by
        rw [div_lt_iff₀ hμ, mul_comm γ μ]

end PaperFormalization
