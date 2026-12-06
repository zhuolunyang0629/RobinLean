module

public import Mathlib.Analysis.Real.Sqrt
import PaperFormalization.Providers.AlphaZero

/-!
# Scalar parameters for the Euler integral construction

The literal radial exponent determines positive Euler parameters with the
required sum and product. These algebraic facts do not construct an ODE solution
or assert any analytic properties of an integral.
-/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The normalized radial exponent lies strictly between zero and one and
satisfies its defining quadratic equation. -/
theorem alpha_pos_lt_one_and_quadratic
    (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (hγ : 1 < γ) :
    let α : ℝ :=
      (-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 +
          4 * ((n : ℝ) - 2 + 2 / γ))) / 2
    0 < α ∧ α < 1 ∧ α ^ 2 + ((n : ℝ) - 1) * α = (n : ℝ) - 2 + 2 / γ := by
  dsimp only
  have hnR : (2 : ℝ) ≤ (n : ℝ) := (Nat.cast_le (α := ℝ)).2 hn
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hbase : 0 ≤ (n : ℝ) - 1 := by linarith only [hnR]
  have hfrac_pos : 0 < (2 : ℝ) / γ := div_pos (by norm_num) hγ_pos
  have hterm : 0 < (n : ℝ) - 2 + 2 / γ :=
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr hnR) hfrac_pos
  have hfrac_lt : (2 : ℝ) / γ < 2 := by
    apply (div_lt_iff₀ hγ_pos).2
    linarith only [hγ]
  have hdisc : 0 ≤ ((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ) :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hterm.le)
  refine ⟨quadratic_root_pos _ _ hbase hterm, ?_, quadratic_root_identity _ _ hdisc⟩
  apply (quadratic_root_lt_iff _ _ 1 hbase zero_lt_one).2
  linarith only [hfrac_lt]

/-- The parameters determined by the literal radial exponent are in the Euler
integrability range and have the sum and product needed for the ODE identity. -/
theorem euler_parameters_pos_and_identities
    (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (hγ : 1 < γ) :
    let α : ℝ :=
      (-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 +
          4 * ((n : ℝ) - 2 + 2 / γ))) / 2
    let a : ℝ := (1 - α) / 2
    let b : ℝ := ((n : ℝ) + α) / 2
    0 < a ∧ a < 1 / 2 ∧ 1 < b ∧
      a + b = ((n : ℝ) + 1) / 2 ∧ a * b = (1 - 1 / γ) / 2 := by
  let α : ℝ :=
    (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 +
        4 * ((n : ℝ) - 2 + 2 / γ))) / 2
  change 0 < (1 - α) / 2 ∧ (1 - α) / 2 < 1 / 2 ∧ 1 < ((n : ℝ) + α) / 2 ∧
    (1 - α) / 2 + ((n : ℝ) + α) / 2 = ((n : ℝ) + 1) / 2 ∧
    ((1 - α) / 2) * (((n : ℝ) + α) / 2) = (1 - 1 / γ) / 2
  have hα : 0 < α ∧ α < 1 ∧
      α ^ 2 + ((n : ℝ) - 1) * α = (n : ℝ) - 2 + 2 / γ :=
    alpha_pos_lt_one_and_quadratic n hn γ hγ
  obtain ⟨hα_pos, hα_lt, hα_eq⟩ := hα
  have hnR : (2 : ℝ) ≤ (n : ℝ) := (Nat.cast_le (α := ℝ)).2 hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hα_lt]
  · linarith only [hα_pos]
  · linarith only [hnR, hα_pos]
  · ring
  · calc
      ((1 - α) / 2) * (((n : ℝ) + α) / 2) =
          ((n : ℝ) - (α ^ 2 + ((n : ℝ) - 1) * α)) / 4 := by ring
      _ = ((n : ℝ) - ((n : ℝ) - 2 + 2 / γ)) / 4 := by rw [hα_eq]
      _ = (1 - 1 / γ) / 2 := by ring

end PaperFormalization.Internal
