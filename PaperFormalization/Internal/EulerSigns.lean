module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperFormalization.Internal.EulerKernel
import PaperFormalization.Internal.EulerDerivative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Contiguous identity and signs for literal Euler integrals

An elementary identity between shifted integral kernels gives two strict sign
conclusions for the actual parameter derivative. No radial function, differential
equation, boundary normalization, or chosen solution is used.
-/

set_option autoImplicit false

public section

open MeasureTheory Set

namespace PaperFormalization.Internal

/-- The affine factor gives a contiguous identity between three literal Euler integrals. -/
theorem integral_eulerKernel_contiguous
    (a b p x : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hx : -1 < x) :
    (∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) p) =
      (∫ t in (0 : ℝ)..1,
        Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
          Real.rpow (1 + x * t) (p - 1)) +
      x * (∫ t in (0 : ℝ)..1,
        Real.rpow t b * Real.rpow (1 - t) (a - 1) *
          Real.rpow (1 + x * t) (p - 1)) := by
  let K₀ : ℝ → ℝ := fun t =>
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
      Real.rpow (1 + x * t) (p - 1)
  let K₁ : ℝ → ℝ := fun t =>
    Real.rpow t b * Real.rpow (1 - t) (a - 1) *
      Real.rpow (1 + x * t) (p - 1)
  have h₀ : IntervalIntegrable K₀ volume 0 1 :=
    intervalIntegrable_eulerKernel a b x (p - 1) ha hb hx
  have hb' : 1 ≤ b + 1 := hb.trans (le_add_of_nonneg_right zero_le_one)
  have h₁ : IntervalIntegrable K₁ volume 0 1 := by
    simpa only [K₁, add_sub_cancel_right] using
      intervalIntegrable_eulerKernel a (b + 1) x (p - 1) ha hb' hx
  change (∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
        Real.rpow (1 + x * t) p) =
    (∫ t in (0 : ℝ)..1, K₀ t) + x * (∫ t in (0 : ℝ)..1, K₁ t)
  calc
    _ = ∫ t in (0 : ℝ)..1, K₀ t + x * K₁ t := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro t ht
      have hq_ne : 1 + x * t ≠ 0 :=
        (one_add_mul_pos_of_mem_Icc x t hx ⟨ht.1.le, ht.2.le⟩).ne'
      have hq_shift : Real.rpow (1 + x * t) p =
          Real.rpow (1 + x * t) (p - 1) * (1 + x * t) := by
        simpa only [Real.rpow_eq_pow, sub_add_cancel] using
          Real.rpow_add_one hq_ne (p - 1)
      have ht_shift : Real.rpow t b = Real.rpow t (b - 1) * t := by
        simpa only [Real.rpow_eq_pow, sub_add_cancel] using
          Real.rpow_add_one ht.1.ne' (b - 1)
      dsimp only [K₀, K₁]
      rw [hq_shift, ht_shift]
      simp only [Real.rpow_eq_pow]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add h₀ (h₁.const_mul x),
        intervalIntegral.integral_const_mul]

/-- The radial first-derivative expression for a literal Euler integral is positive
when its affine parameter and its linear coefficient are nonnegative. -/
theorem integral_eulerKernel_add_two_mul_deriv_pos
    (a b p x : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hp : p ≤ 0)
    (hcoeff : 0 ≤ 1 + 2 * p) (hx : 0 ≤ x) :
    let Y : ℝ → ℝ := fun z => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + z * t) p
    0 < Y x + 2 * x * deriv Y x := by
  let Y : ℝ → ℝ := fun z => ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + z * t) p
  let I₀ : ℝ := ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
      Real.rpow (1 + x * t) (p - 1)
  let I₁ : ℝ := ∫ t in (0 : ℝ)..1,
    Real.rpow t b * Real.rpow (1 - t) (a - 1) *
      Real.rpow (1 + x * t) (p - 1)
  change 0 < Y x + 2 * x * deriv Y x
  have hx_dom : -1 < x := lt_of_lt_of_le (by norm_num) hx
  have hcontig : Y x = I₀ + x * I₁ :=
    integral_eulerKernel_contiguous a b p x ha hb hx_dom
  have hderiv : deriv Y x = p * I₁ :=
    (hasDerivAt_integral_eulerKernel a b p x ha hb hp hx_dom).deriv
  have hI₀ : 0 < I₀ := integral_eulerKernel_pos a b x (p - 1) ha hb hx_dom
  have hb' : 1 ≤ b + 1 := hb.trans (le_add_of_nonneg_right zero_le_one)
  have hI₁ : 0 < I₁ := by
    simpa only [I₁, add_sub_cancel_right] using
      integral_eulerKernel_pos a (b + 1) x (p - 1) ha hb' hx_dom
  have heq : Y x + 2 * x * deriv Y x = I₀ + (1 + 2 * p) * x * I₁ := by
    rw [hcontig, hderiv]
    ring
  rw [heq]
  exact add_pos_of_pos_of_nonneg hI₀ (mul_nonneg (mul_nonneg hcoeff hx) hI₁.le)

/-- The radial first-derivative expression strictly exceeds its exponent multiple
for every parameter in the open affine domain when the exponent is negative. -/
theorem mul_integral_eulerKernel_lt_add_two_mul_deriv
    (a b p x : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hp : p < 0) (hx : -1 < x) :
    let Y : ℝ → ℝ := fun z => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + z * t) p
    (1 + 2 * p) * Y x < Y x + 2 * x * deriv Y x := by
  let Y : ℝ → ℝ := fun z => ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + z * t) p
  let I₀ : ℝ := ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
      Real.rpow (1 + x * t) (p - 1)
  let I₁ : ℝ := ∫ t in (0 : ℝ)..1,
    Real.rpow t b * Real.rpow (1 - t) (a - 1) *
      Real.rpow (1 + x * t) (p - 1)
  change (1 + 2 * p) * Y x < Y x + 2 * x * deriv Y x
  have hcontig : Y x = I₀ + x * I₁ :=
    integral_eulerKernel_contiguous a b p x ha hb hx
  have hderiv : deriv Y x = p * I₁ :=
    (hasDerivAt_integral_eulerKernel a b p x ha hb hp.le hx).deriv
  have hI₀ : 0 < I₀ := integral_eulerKernel_pos a b x (p - 1) ha hb hx
  have heq : (Y x + 2 * x * deriv Y x) - (1 + 2 * p) * Y x = (-2 * p) * I₀ := by
    rw [hcontig, hderiv]
    ring
  apply sub_pos.mp
  rw [heq]
  exact mul_pos (mul_pos_of_neg_of_neg (by norm_num) hp) hI₀

end PaperFormalization.Internal
