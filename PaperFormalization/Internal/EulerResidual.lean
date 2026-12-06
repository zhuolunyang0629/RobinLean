module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperFormalization.Internal.EulerKernel
import PaperFormalization.Internal.EulerDerivative
import PaperFormalization.Internal.EulerSmoothness
import PaperFormalization.Internal.EulerFTCIntegrand
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Euler differential identity from the literal integral

The vanishing residual follows from the endpoint-safe FTC identity and
parameter differentiation. No differential equation is an input assumption.
-/

set_option autoImplicit false
public section
open MeasureTheory Set
namespace PaperFormalization.Internal

/-- The three shifted kernel integrals have the Euler residual cancellation. -/
theorem integral_eulerKernel_residual_eq_zero
    (a b x : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hx : -1 < x) :
    x * (1 + x) * ((-a) * (-a - 1)) *
        (∫ t in (0 : ℝ)..1, Real.rpow t (b + 1) * Real.rpow (1 - t) (a - 1) *
          Real.rpow (1 + x * t) (-a - 2)) +
      ((a + b) + (a + b + 1) * x) * (-a) *
        (∫ t in (0 : ℝ)..1, Real.rpow t b * Real.rpow (1 - t) (a - 1) *
          Real.rpow (1 + x * t) (-a - 1)) +
      a * b *
        (∫ t in (0 : ℝ)..1, Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
          Real.rpow (1 + x * t) (-a)) = 0 := by
  let K₀ : ℝ → ℝ := fun t => Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
    Real.rpow (1 + x * t) (-a)
  let K₁ : ℝ → ℝ := fun t => Real.rpow t b * Real.rpow (1 - t) (a - 1) *
    Real.rpow (1 + x * t) (-a - 1)
  let K₂ : ℝ → ℝ := fun t => Real.rpow t (b + 1) * Real.rpow (1 - t) (a - 1) *
    Real.rpow (1 + x * t) (-a - 2)
  let T' : ℝ → ℝ := fun t =>
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
      Real.rpow (1 + x * t) (-a - 2) *
      (b + (-(a + b) + (b - a - 1) * x) * t + (1 - b) * x * t ^ 2)
  let A : ℝ := x * (1 + x) * ((-a) * (-a - 1))
  let B : ℝ := ((a + b) + (a + b + 1) * x) * (-a)
  have h₀ : IntervalIntegrable K₀ volume 0 1 :=
    intervalIntegrable_eulerKernel a b x (-a) ha hb hx
  have h₁ : IntervalIntegrable K₁ volume 0 1 := by
    have hb' : 1 ≤ b + 1 := hb.trans (le_add_of_nonneg_right zero_le_one)
    simpa only [K₁, add_sub_cancel_right] using
      intervalIntegrable_eulerKernel a (b + 1) x (-a - 1) ha hb' hx
  have h₂ : IntervalIntegrable K₂ volume 0 1 := by
    have hb' : 1 ≤ b + 2 := by linarith only [hb]
    have he : b + 2 - 1 = b + 1 := by ring
    simpa only [K₂, he] using
      intervalIntegrable_eulerKernel a (b + 2) x (-a - 2) ha hb' hx
  change A * (∫ t in (0 : ℝ)..1, K₂ t) + B * (∫ t in (0 : ℝ)..1, K₁ t) +
    a * b * (∫ t in (0 : ℝ)..1, K₀ t) = 0
  calc
    _ = ∫ t in (0 : ℝ)..1, A * K₂ t + B * K₁ t + (a * b) * K₀ t := by
      rw [intervalIntegral.integral_add ((h₂.const_mul A).add (h₁.const_mul B))
        (h₀.const_mul (a * b)),
        intervalIntegral.integral_add (h₂.const_mul A) (h₁.const_mul B)]
      simp only [intervalIntegral.integral_const_mul]
    _ = a * ∫ t in (0 : ℝ)..1, T' t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro t ht
      have ht_ne : t ≠ 0 := ht.1.ne'
      have hq_ne : 1 + x * t ≠ 0 :=
        (one_add_mul_pos_of_mem_Icc x t hx ⟨ht.1.le, ht.2.le⟩).ne'
      have ht₁ : Real.rpow t b = Real.rpow t (b - 1) * t := by
        simpa only [Real.rpow_eq_pow, sub_add_cancel] using Real.rpow_add_one ht_ne (b - 1)
      have ht₂ : Real.rpow t (b + 1) = Real.rpow t (b - 1) * t * t := by
        have hstep : Real.rpow t (b + 1) = Real.rpow t b * t := by
          simpa only [Real.rpow_eq_pow] using Real.rpow_add_one ht_ne b
        rw [hstep, ht₁]
      have hq₁ : Real.rpow (1 + x * t) (-a - 1) =
          Real.rpow (1 + x * t) (-a - 2) * (1 + x * t) := by
        have he : -a - 2 + 1 = -a - 1 := by ring
        simpa only [Real.rpow_eq_pow, he] using Real.rpow_add_one hq_ne (-a - 2)
      have hq₀ : Real.rpow (1 + x * t) (-a) =
          Real.rpow (1 + x * t) (-a - 2) * (1 + x * t) * (1 + x * t) := by
        have he : -a - 1 + 1 = -a := by ring
        calc
          _ = Real.rpow (1 + x * t) (-a - 1) * (1 + x * t) := by
            simpa only [Real.rpow_eq_pow, he] using Real.rpow_add_one hq_ne (-a - 1)
          _ = _ := by rw [hq₁]
      dsimp only [A, B, K₀, K₁, K₂, T']
      rw [ht₂, ht₁, hq₀, hq₁]
      simp only [Real.rpow_eq_pow]
      ring
    _ = 0 := by
      have hzero : (∫ t in (0 : ℝ)..1, T' t) = 0 :=
        integral_eulerFTCIntegrand_derivative_eq_zero a b x ha hb hx
      rw [hzero, mul_zero]

/-- The literal Euler integral satisfies its second-order equation on x>−1. -/
theorem euler_ode_integral_eulerKernel
    (a b x : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hx : -1 < x) :
    let Y : ℝ → ℝ := fun z => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + z * t) (-a)
    x * (1 + x) * deriv (deriv Y) x +
      ((a + b) + (a + b + 1) * x) * deriv Y x + a * b * Y x = 0 := by
  dsimp only
  rw [deriv2_integral_eulerKernel a b (-a) x ha hb (neg_nonpos.mpr ha.le) hx,
    (hasDerivAt_integral_eulerKernel a b (-a) x ha hb (neg_nonpos.mpr ha.le) hx).deriv]
  simpa only [mul_assoc] using integral_eulerKernel_residual_eq_zero a b x ha hb hx

end PaperFormalization.Internal
