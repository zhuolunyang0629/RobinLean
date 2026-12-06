module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperFormalization.Internal.EulerParameters
import PaperFormalization.Internal.EulerResidual
import PaperFormalization.Internal.RadialEulerAlgebra
import PaperFormalization.Internal.RadialEulerCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The differential equation for the explicitly normalized Euler witness

All parameter identities and differential equations are derived from the literal
integral. No ODE solution or residual identity is an input assumption.
-/

set_option autoImplicit false
public section
open MeasureTheory
namespace PaperFormalization.Internal

/-- The literal Euler witness with the source parameters solves the radial equation. -/
theorem normalized_radial_eulerKernel_ode
    (n : ℕ) (hn : 2 ≤ n) (γ ε r : ℝ) (hγ : 1 < γ) (hε : 0 < ε) (hr : 0 < r) :
    let α : ℝ :=
      (-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2
    let a : ℝ := (1 - α) / 2
    let b : ℝ := ((n : ℝ) + α) / 2
    let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) (-a)
    let D : ℝ := Y ((1 / 2 : ℝ) ^ 2 / ε)
    let h : ℝ → ℝ := fun s => s * Y (s ^ 2 / ε) / D
    deriv (deriv h) r +
      (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv h r -
      (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * h r = 0 := by
  let α : ℝ :=
    (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2
  let a : ℝ := (1 - α) / 2
  let b : ℝ := ((n : ℝ) + α) / 2
  let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) (-a)
  let D : ℝ := Y ((1 / 2 : ℝ) ^ 2 / ε)
  let f : ℝ → ℝ := fun s => s * Y (s ^ 2 / ε)
  let h : ℝ → ℝ := fun s => f s / D
  let x : ℝ := r ^ 2 / ε
  let P : ℝ := ((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)
  let Q : ℝ := ((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))
  change deriv (deriv h) r + P * deriv h r - Q * h r = 0
  have hparams : 0 < a ∧ a < 1 / 2 ∧ 1 < b ∧
      a + b = ((n : ℝ) + 1) / 2 ∧ a * b = (1 - 1 / γ) / 2 :=
    euler_parameters_pos_and_identities n hn γ hγ
  obtain ⟨ha, _, hb, hsum, hprod⟩ := hparams
  have hp : -a ≤ 0 := neg_nonpos.mpr ha.le
  have hx : -1 < x :=
    lt_of_lt_of_le (by norm_num) (div_nonneg (sq_nonneg r) hε.le)
  have hfirst : deriv f r = Y x + 2 * x * deriv Y x :=
    (hasDerivAt_radial_eulerKernel a b (-a) ε r ha hb.le hp hε).deriv
  have hsecond : deriv (deriv f) r =
      (6 * r / ε) * deriv Y x + (4 * r * x / ε) * deriv (deriv Y) x :=
    deriv2_radial_eulerKernel a b (-a) ε r ha hb.le hp hε
  have hEuler : x * (1 + x) * deriv (deriv Y) x +
      ((a + b) + (a + b + 1) * x) * deriv Y x + a * b * Y x = 0 :=
    euler_ode_integral_eulerKernel a b x ha hb.le hx
  have hEuler' : x * (1 + x) * deriv (deriv Y) x +
      (((n : ℝ) + 1) / 2 + (((n : ℝ) + 1) / 2 + 1) * x) * deriv Y x +
      ((1 - 1 / γ) / 2) * Y x = 0 := by
    simpa only [hsum, hprod] using hEuler
  have hraw : deriv (deriv f) r + P * deriv f r - Q * f r = 0 := by
    rw [hfirst, hsecond]
    change ((6 * r / ε) * deriv Y x + (4 * r * x / ε) * deriv (deriv Y) x) +
      P * (Y x + 2 * x * deriv Y x) - Q * (r * Y x) = 0
    have hden : ε + r ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hε (sq_nonneg r)).ne'
    have halgebra := radial_operator_eq_euler_residual (n : ℝ) γ ε r
      (Y x) (deriv Y x) (deriv (deriv Y) x)
      (zero_lt_one.trans hγ).ne' hε.ne' hr.ne' hden
    change _ = (4 * r / (ε + r ^ 2)) *
      (x * (1 + x) * deriv (deriv Y) x +
        (((n : ℝ) + 1) / 2 + (((n : ℝ) + 1) / 2 + 1) * x) * deriv Y x +
        ((1 - 1 / γ) / 2) * Y x) at halgebra
    exact halgebra.trans (by rw [hEuler', mul_zero])
  have hnormfirst : deriv h = fun s => deriv f s / D := by
    funext s
    exact deriv_div_const D
  have hnormsecond : deriv (deriv h) r = deriv (deriv f) r / D := by
    rw [hnormfirst]
    exact deriv_div_const D
  rw [hnormsecond, hnormfirst]
  change deriv (deriv f) r / D + P * (deriv f r / D) - Q * (f r / D) = 0
  calc
    _ = (deriv (deriv f) r + P * deriv f r - Q * f r) / D := by ring
    _ = 0 := by rw [hraw, zero_div]

end PaperFormalization.Internal
