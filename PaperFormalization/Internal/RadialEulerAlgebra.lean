module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Coefficient identities for radial Euler conversion

These scalar identities do not assert an ODE solution. The later calculus
application must substitute actual first and second derivatives.
-/

set_option autoImplicit false
public section
namespace PaperFormalization.Internal

/-- The zeroth-order magnitude in the radial operator is positive for every radius when epsilon and gamma are positive. -/
theorem radial_ode_zeroth_coefficient_pos
    (n : ℕ) (hn : 2 ≤ n) (γ ε r : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) :
    0 < ((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := (Nat.cast_le (α := ℝ)).2 hn
  have hden : 0 < ε + r ^ 2 := add_pos_of_pos_of_nonneg hε (sq_nonneg r)
  exact add_pos_of_nonneg_of_pos
    (div_nonneg (sub_nonneg.mpr hnR) (sq_nonneg r))
    (mul_pos (div_pos (by norm_num) hγ) (div_pos zero_lt_one hden))

/-- Substitution of the radial chain-rule expressions gives exactly the Euler residual. -/
theorem radial_operator_eq_euler_residual
    (n γ ε r y₀ y₁ y₂ : ℝ)
    (hγ : γ ≠ 0) (hε : ε ≠ 0) (hr : r ≠ 0) (hden : ε + r ^ 2 ≠ 0) :
    ((6 * r / ε) * y₁ + (4 * r * (r ^ 2 / ε) / ε) * y₂) +
      ((n - 2) / r + 2 * r / (ε + r ^ 2)) *
        (y₀ + 2 * (r ^ 2 / ε) * y₁) -
      ((n - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * (r * y₀) =
      (4 * r / (ε + r ^ 2)) *
        ((r ^ 2 / ε) * (1 + r ^ 2 / ε) * y₂ +
          ((n + 1) / 2 + ((n + 1) / 2 + 1) * (r ^ 2 / ε)) * y₁ +
          ((1 - 1 / γ) / 2) * y₀) := by
  field_simp [hγ, hε, hr, hden]
  ring

end PaperFormalization.Internal
