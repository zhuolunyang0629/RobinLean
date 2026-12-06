module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Integrability and positive mass of an Euler weight

These conditional facts concern only the literal scalar weight. They do not construct
an ODE solution or establish the parameter conditions for an application. When the
first parameter is less than one, the second factor may be singular at the endpoint;
its integrability is obtained from the power-integrability theorem, not continuity.
-/

public section

open MeasureTheory

namespace PaperFormalization.Internal

/-- The Euler weight is interval integrable when its possibly singular endpoint
exponent is greater than minus one and its other exponent is nonnegative. -/
theorem intervalIntegrable_rpow_mul_one_sub_rpow
    (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b) :
    IntervalIntegrable
      (fun t : ℝ => Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1)) volume 0 1 := by
  have hpow : IntervalIntegrable (fun t : ℝ => Real.rpow t (a - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow'
      (by simpa only [zero_sub] using sub_lt_sub_right ha 1)
  have hreflect : IntervalIntegrable (fun t : ℝ => Real.rpow (1 - t) (a - 1))
      volume 0 1 := by
    simpa only [sub_zero, sub_self] using (hpow.comp_sub_left 1).symm
  exact hreflect.continuousOn_mul
    (Real.continuous_rpow_const (sub_nonneg.mpr hb)).continuousOn

/-- The integrable Euler weight has strictly positive mass on the unit interval. -/
theorem integral_rpow_mul_one_sub_rpow_pos
    (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b) :
    0 < ∫ t in (0 : ℝ)..1, Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_rpow_mul_one_sub_rpow a b ha hb) ?_ zero_lt_one
  intro t ht
  exact mul_pos (Real.rpow_pos_of_pos ht.1 (b - 1))
    (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) (a - 1))

end PaperFormalization.Internal
