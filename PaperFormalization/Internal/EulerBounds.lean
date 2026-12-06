module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperFormalization.Internal.EulerWeight
import PaperFormalization.Internal.EulerKernel
import PaperFormalization.Internal.EulerDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Scalar bounds and monotonicity of an Euler integral

The weight is integrable even when it is singular at the right endpoint. The
comparison uses only nonnegative weights and positive affine bases. These
ordinary scalar facts do not define or establish a source ODE solution.
-/

public section

open MeasureTheory Set

namespace PaperFormalization.Internal

/-- For nonnegative parameter and nonpositive exponent, the Euler integral lies
between the weight mass multiplied by the endpoint factor and the weight mass. -/
theorem integral_eulerKernel_bounds
    (a b p x : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hp : p ≤ 0) (hx : 0 ≤ x) :
    let W : ℝ := ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1)
    let J : ℝ → ℝ := fun z => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
        Real.rpow (1 + z * t) p
    Real.rpow (1 + x) p * W ≤ J x ∧ J x ≤ W := by
  dsimp only
  let w : ℝ → ℝ := fun t => Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1)
  have hxdomain : -1 < x := neg_one_lt_zero.trans_le hx
  have hwint : IntervalIntegrable w volume 0 1 :=
    intervalIntegrable_rpow_mul_one_sub_rpow a b ha hb
  have hkint : IntervalIntegrable
      (fun t : ℝ => w t * Real.rpow (1 + x * t) p) volume 0 1 :=
    intervalIntegrable_eulerKernel a b x p ha hb hxdomain
  have hw_nonneg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ w t := by
    exact mul_nonneg (Real.rpow_nonneg ht.1 (b - 1))
      (Real.rpow_nonneg (sub_nonneg.mpr ht.2) (a - 1))
  have hbase_lower (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 ≤ 1 + x * t :=
    le_add_of_nonneg_right (mul_nonneg hx ht.1)
  have hbase_upper (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 + x * t ≤ 1 + x := by
    have hmul : x * t ≤ x := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hx
    exact add_le_add (le_refl (1 : ℝ)) hmul
  have hlower_point (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Real.rpow (1 + x) p * w t ≤ w t * Real.rpow (1 + x * t) p := by
    have hfactor : Real.rpow (1 + x) p ≤ Real.rpow (1 + x * t) p := by
      simpa only [Real.rpow_eq_pow] using
        Real.rpow_le_rpow_of_nonpos
          (zero_lt_one.trans_le (hbase_lower t ht)) (hbase_upper t ht) hp
    calc
      Real.rpow (1 + x) p * w t = w t * Real.rpow (1 + x) p := mul_comm _ _
      _ ≤ w t * Real.rpow (1 + x * t) p :=
        mul_le_mul_of_nonneg_left hfactor (hw_nonneg t ht)
  have hupper_point (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      w t * Real.rpow (1 + x * t) p ≤ w t := by
    have hfactor : Real.rpow (1 + x * t) p ≤ 1 := by
      simpa only [Real.rpow_eq_pow, Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos zero_lt_one (hbase_lower t ht) hp
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hfactor (hw_nonneg t ht)
  have hlower := intervalIntegral.integral_mono_on zero_le_one
    (hwint.const_mul (Real.rpow (1 + x) p)) hkint hlower_point
  have hupper := intervalIntegral.integral_mono_on zero_le_one hkint hwint hupper_point
  change Real.rpow (1 + x) p * (∫ t in (0 : ℝ)..1, w t) ≤
      (∫ t in (0 : ℝ)..1, w t * Real.rpow (1 + x * t) p) ∧
    (∫ t in (0 : ℝ)..1, w t * Real.rpow (1 + x * t) p) ≤ ∫ t in (0 : ℝ)..1, w t
  refine ⟨?_, hupper⟩
  simpa only [intervalIntegral.integral_const_mul] using hlower

/-- A negative affine-factor exponent makes the literal Euler integral strictly
decreasing throughout its open parameter domain. -/
theorem strictAntiOn_integral_eulerKernel
    (a b p : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hp : p < 0) :
    let J : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
        Real.rpow (1 + x * t) p
    StrictAntiOn J (Ioi (-1 : ℝ)) := by
  dsimp only
  apply strictAntiOn_of_deriv_neg (convex_Ioi (-1 : ℝ))
  · intro x hx
    exact (hasDerivAt_integral_eulerKernel a b p x ha hb hp.le hx).continuousAt.continuousWithinAt
  · intro x hx
    have hxdomain : -1 < x := interior_subset hx
    rw [(hasDerivAt_integral_eulerKernel a b p x ha hb hp.le hxdomain).deriv]
    have hb' : 1 ≤ b + 1 := hb.trans (le_add_of_nonneg_right zero_le_one)
    have hpos : 0 < ∫ t in (0 : ℝ)..1,
        Real.rpow t b * Real.rpow (1 - t) (a - 1) *
          Real.rpow (1 + x * t) (p - 1) := by
      simpa only [add_sub_cancel_right] using
        integral_eulerKernel_pos a (b + 1) x (p - 1) ha hb' hxdomain
    exact mul_neg_of_neg_of_pos hp hpos

end PaperFormalization.Internal
