module

public import PaperFormalization.Internal.H1Endpoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Scaling the scalar endpoint estimate

Affine reparameterization of the unit interval gives an estimate on every
positive interval length, with its explicit length-dependent coefficients.
-/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The homogeneous endpoint estimate for an interval of any positive length. -/
theorem mul_sq_apply_zero_le_integral_sq_add_integral_deriv_sq
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a : ℝ} (ha : 0 < a) :
    a * (f 0) ^ 2 ≤ 2 * (∫ x in (0 : ℝ)..a, (f x) ^ 2) +
      a ^ 2 * (∫ x in (0 : ℝ)..a, (deriv f x) ^ 2) := by
  have hcomp : ContDiff ℝ 1 (fun x => f (a * x)) :=
    hf.comp (contDiff_const.mul contDiff_id)
  have hderiv (x : ℝ) : deriv (fun y => f (a * y)) x = deriv f (a * x) * a := by
    simpa only [id_eq, mul_one, Function.comp_def] using
      ((hf.differentiable_one (a * x)).hasDerivAt.comp x
        ((hasDerivAt_id x).const_mul a)).deriv
  have hId : (∫ x in (0 : ℝ)..1, (deriv (fun y => f (a * y)) x) ^ 2) =
      a ^ 2 * (∫ x in (0 : ℝ)..1, (deriv f (a * x)) ^ 2) := by
    calc
      _ = ∫ x in (0 : ℝ)..1, a ^ 2 * (deriv f (a * x)) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only
        rw [hderiv, mul_pow]
        ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hI0 : a * (∫ x in (0 : ℝ)..1, (f (a * x)) ^ 2) =
      ∫ x in (0 : ℝ)..a, (f x) ^ 2 := by
    simpa only [smul_eq_mul, mul_zero, mul_one] using
      intervalIntegral.smul_integral_comp_mul_left (fun x => (f x) ^ 2)
        (a := (0 : ℝ)) (b := 1) a
  have hI1 : a * (∫ x in (0 : ℝ)..1, (deriv f (a * x)) ^ 2) =
      ∫ x in (0 : ℝ)..a, (deriv f x) ^ 2 := by
    simpa only [smul_eq_mul, mul_zero, mul_one] using
      intervalIntegral.smul_integral_comp_mul_left (fun x => (deriv f x) ^ 2)
        (a := (0 : ℝ)) (b := 1) a
  have hunit := sq_apply_zero_le_integral_sq_add_integral_deriv_sq hcomp
  simp only [mul_zero] at hunit
  rw [hId] at hunit
  calc
    a * (f 0) ^ 2 ≤ a *
        (2 * (∫ x in (0 : ℝ)..1, (f (a * x)) ^ 2) +
          a ^ 2 * (∫ x in (0 : ℝ)..1, (deriv f (a * x)) ^ 2)) :=
      mul_le_mul_of_nonneg_left hunit ha.le
    _ = 2 * (a * (∫ x in (0 : ℝ)..1, (f (a * x)) ^ 2)) +
        a ^ 2 * (a * (∫ x in (0 : ℝ)..1, (deriv f (a * x)) ^ 2)) := by ring
    _ = _ := by rw [hI0, hI1]

end PaperFormalization.Internal

end
