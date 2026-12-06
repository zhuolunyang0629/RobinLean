module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A scalar endpoint estimate on the unit interval

The endpoint square is controlled by the function and derivative square
integrals. This smooth one-dimensional estimate is an ingredient for later
trace bounds; it asserts no boundary operator on an H¹ space.
-/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The value at zero of an ambient C¹ real function is controlled by its
function and derivative square integrals on the unit interval. -/
theorem sq_apply_zero_le_integral_sq_add_integral_deriv_sq
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    (f 0) ^ 2 ≤ 2 * (∫ x in (0 : ℝ)..1, (f x) ^ 2) +
      ∫ x in (0 : ℝ)..1, (deriv f x) ^ 2 := by
  have hfc : Continuous f := hf.continuous
  have hdc : Continuous (deriv f) := hf.continuous_deriv_one
  have hderiv (x : ℝ) :
      HasDerivAt (fun y => (1 - y) * (f y) ^ 2)
        (-(f x) ^ 2 + 2 * (1 - x) * f x * deriv f x) x := by
    have ht : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa only [id_eq] using (hasDerivAt_id x).const_sub 1
    have hp : HasDerivAt (fun y => (f y) ^ 2) (2 * f x * deriv f x) x := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
        (hf.differentiable_one x).hasDerivAt.fun_pow 2
    convert ht.fun_mul hp using 1; ring
  have hi : IntervalIntegrable
      (fun x => -(f x) ^ 2 + 2 * (1 - x) * f x * deriv f x)
      MeasureTheory.volume 0 1 :=
    ((hfc.pow 2).neg.add
      (((continuous_const.mul (continuous_const.sub continuous_id)).mul hfc).mul hdc)).intervalIntegrable 0 1
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) hi
  have hi0 : IntervalIntegrable (fun x => 2 * (f x) ^ 2)
      MeasureTheory.volume 0 1 := ((hfc.pow 2).const_mul 2).intervalIntegrable 0 1
  have hi1 : IntervalIntegrable (fun x => (deriv f x) ^ 2)
      MeasureTheory.volume 0 1 := (hdc.pow 2).intervalIntegrable 0 1
  have hbound : (∫ x in (0 : ℝ)..1,
      -(-(f x) ^ 2 + 2 * (1 - x) * f x * deriv f x)) ≤
      ∫ x in (0 : ℝ)..1, 2 * (f x) ^ 2 + (deriv f x) ^ 2 :=
    intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
    hi.neg (hi0.add hi1)
    (fun x (hx : x ∈ Set.Icc (0 : ℝ) 1) => show
      -(-(f x) ^ 2 + 2 * (1 - x) * f x * deriv f x) ≤
        2 * (f x) ^ 2 + (deriv f x) ^ 2 from by
      have hweight : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
      have h1 := mul_nonneg hweight (sq_nonneg (f x + deriv f x))
      have h2 := mul_nonneg hx.1 (add_nonneg (sq_nonneg (f x)) (sq_nonneg (deriv f x)))
      nlinarith)
  rw [intervalIntegral.integral_neg, hfund] at hbound
  rw [intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const_mul] at hbound
  simpa only [sub_self, zero_mul, sub_zero, one_mul, zero_sub, neg_neg] using hbound

end PaperFormalization.Internal

end
