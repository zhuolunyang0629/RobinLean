module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Radial operator applied to an active power barrier

This scalar calculus identity evaluates the actual first and second derivatives
of a real power minus a constant. Its explicit quadratic parameter premise is
an algebraic condition, to be discharged when applying the identity to the
paper's exponent. No ODE solution or comparison principle is assumed.
-/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- Applying the radial operator to an active power barrier gives its exact
epsilon term and the zeroth-order contribution of its constant shift. -/
theorem radial_operator_rpow_sub_const
    (α K n γ ε r : ℝ) (hr : 0 < r) (hε : 0 < ε) (hγ : 0 < γ)
    (hα : α ^ 2 + (n - 1) * α = n - 2 + 2 / γ) :
    let f : ℝ → ℝ := fun s => Real.rpow s α - K
    deriv (deriv f) r +
      ((n - 2) / r + 2 * r / (ε + r ^ 2)) * deriv f r -
      ((n - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * f r =
      -2 * ε * (α - 1 / γ) * Real.rpow r (α - 2) / (ε + r ^ 2) +
        ((n - 2) / r ^ 2 + (2 / γ) / (ε + r ^ 2)) * K := by
  dsimp only
  have hfirst : deriv (fun s : ℝ => Real.rpow s α - K) =
      fun s : ℝ => α * Real.rpow s (α - 1) := by
    funext s
    simp only [Real.rpow_eq_pow, deriv_sub_const, Real.deriv_rpow_const]
  have hsecond : deriv (deriv (fun s : ℝ => Real.rpow s α - K)) r =
      α * (α - 1) * Real.rpow r (α - 2) := by
    rw [hfirst]
    simp only [Real.rpow_eq_pow, deriv_const_mul_field, Real.deriv_rpow_const,
      show α - 1 - 1 = α - 2 by ring, mul_assoc]
  have hpow_one : Real.rpow r (α - 1) = Real.rpow r (α - 2) * r := by
    have heq : α - 2 + 1 = α - 1 := by ring
    simpa only [Real.rpow_eq_pow, heq] using Real.rpow_add_one hr.ne' (α - 2)
  have hpow_two : Real.rpow r α = Real.rpow r (α - 2) * r ^ 2 := by
    have hstep : Real.rpow r α = Real.rpow r (α - 1) * r := by
      simpa only [Real.rpow_eq_pow, sub_add_cancel] using
        Real.rpow_add_one hr.ne' (α - 1)
    rw [hstep, hpow_one]
    ring
  have hden : ε + r ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg hε (sq_nonneg r)).ne'
  rw [hsecond, hfirst]
  dsimp only
  rw [hpow_two, hpow_one]
  calc
    α * (α - 1) * Real.rpow r (α - 2) +
        ((n - 2) / r + 2 * r / (ε + r ^ 2)) *
          (α * (Real.rpow r (α - 2) * r)) -
        ((n - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) *
          (Real.rpow r (α - 2) * r ^ 2 - K) =
      (-2 * ε * (α - 1 / γ) * Real.rpow r (α - 2) / (ε + r ^ 2) +
        ((n - 2) / r ^ 2 + (2 / γ) / (ε + r ^ 2)) * K) +
      Real.rpow r (α - 2) * (α ^ 2 + (n - 1) * α - (n - 2 + 2 / γ)) := by
        field_simp [hr.ne', hγ.ne', hden]
        ring
    _ = -2 * ε * (α - 1 / γ) * Real.rpow r (α - 2) / (ε + r ^ 2) +
        ((n - 2) / r ^ 2 + (2 / γ) / (ε + r ^ 2)) * K := by
      rw [hα, sub_self, mul_zero, add_zero]

end PaperFormalization.Internal
