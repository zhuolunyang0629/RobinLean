module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperFormalization.Internal.EulerKernel

/-!
# Endpoint-safe integral identity for an Euler integration factor

These literal formulas supply the continuity, endpoint values, and interior
derivative used in the Euler integral argument. Integrability of the derivative
then permits the fundamental theorem of calculus without endpoint derivatives.
No parameter integral is differentiated and no ODE solution is constructed here.
-/

set_option autoImplicit false

public section

open MeasureTheory Set

namespace PaperFormalization.Internal

/-- The Euler integration factor is continuous on the closed unit interval and
vanishes at both endpoints. -/
theorem continuousOn_eulerFTCIntegrand_and_endpoints
    (a b x : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hx : -1 < x) :
    let T : ℝ → ℝ := fun t =>
      Real.rpow t b * Real.rpow (1 - t) a * Real.rpow (1 + x * t) (-a - 1)
    ContinuousOn T (Icc 0 1) ∧ T 0 = 0 ∧ T 1 = 0 := by
  dsimp only
  have hfirst : Continuous (fun t : ℝ => Real.rpow t b) :=
    Real.continuous_rpow_const (zero_le_one.trans hb)
  have hsecond : Continuous (fun t : ℝ => Real.rpow (1 - t) a) :=
    (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr ha.le)
  have hbase : Continuous (fun t : ℝ => 1 + x * t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hthird : ContinuousOn (fun t : ℝ => Real.rpow (1 + x * t) (-a - 1))
      (Icc 0 1) :=
    hbase.continuousOn.rpow_const
      (fun t ht => Or.inl (one_add_mul_pos_of_mem_Icc x t hx ht).ne')
  refine ⟨(hfirst.continuousOn.mul hsecond.continuousOn).mul hthird, ?_, ?_⟩
  · simp only [Real.rpow_eq_pow, Real.zero_rpow (zero_lt_one.trans_le hb).ne', zero_mul]
  · simp only [Real.rpow_eq_pow, sub_self, Real.zero_rpow ha.ne', mul_zero, zero_mul]

/-- In the open unit interval the derivative of the Euler integration factor
is its lower-power kernel times an explicit quadratic polynomial. -/
theorem hasDerivAt_eulerFTCIntegrand
    (a b x t : ℝ) (hx : -1 < x) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun u : ℝ =>
        Real.rpow u b * Real.rpow (1 - u) a * Real.rpow (1 + x * u) (-a - 1))
      (Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
        Real.rpow (1 + x * t) (-a - 2) *
        (b + (-(a + b) + (b - a - 1) * x) * t + (1 - b) * x * t ^ 2)) t := by
  have ht_pos : 0 < t := ht.1
  have hs_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hq_pos : 0 < 1 + x * t :=
    one_add_mul_pos_of_mem_Icc x t hx ⟨ht.1.le, ht.2.le⟩
  have hfirst : HasDerivAt (fun u : ℝ => Real.rpow u b)
      (b * Real.rpow t (b - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
  have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
    (hasDerivAt_id t).const_sub 1
  have hsecond : HasDerivAt (fun u : ℝ => Real.rpow (1 - u) a)
      ((-1) * a * Real.rpow (1 - t) (a - 1)) t :=
    hsub.rpow_const (Or.inl hs_pos.ne')
  have hbase : HasDerivAt (fun u : ℝ => 1 + x * u) x t :=
    (hasDerivAt_const_mul x).const_add 1
  have hexp : -a - 1 - 1 = -a - 2 := by ring
  have hthird : HasDerivAt (fun u : ℝ => Real.rpow (1 + x * u) (-a - 1))
      (x * (-a - 1) * Real.rpow (1 + x * t) (-a - 2)) t := by
    simpa only [Real.rpow_eq_pow, hexp] using
      hbase.rpow_const (p := -a - 1) (Or.inl hq_pos.ne')
  have ht_pow : Real.rpow t b = Real.rpow t (b - 1) * t := by
    simpa only [Real.rpow_eq_pow, sub_add_cancel] using Real.rpow_add_one ht_pos.ne' (b - 1)
  have hs_pow : Real.rpow (1 - t) a = Real.rpow (1 - t) (a - 1) * (1 - t) := by
    simpa only [Real.rpow_eq_pow, sub_add_cancel] using Real.rpow_add_one hs_pos.ne' (a - 1)
  have hq_pow : Real.rpow (1 + x * t) (-a - 1) =
      Real.rpow (1 + x * t) (-a - 2) * (1 + x * t) := by
    have hexp_add : -a - 2 + 1 = -a - 1 := by ring
    simpa only [Real.rpow_eq_pow, hexp_add] using Real.rpow_add_one hq_pos.ne' (-a - 2)
  apply ((hfirst.mul hsecond).mul hthird).congr_deriv
  simp only [Pi.mul_apply]
  rw [ht_pow, hs_pow, hq_pow]
  simp only [Real.rpow_eq_pow]
  ring

/-- The literal derivative kernel has zero integral on the unit interval.
The fundamental theorem is applied with derivatives only in the open interval. -/
theorem integral_eulerFTCIntegrand_derivative_eq_zero
    (a b x : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hx : -1 < x) :
    (∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
        Real.rpow (1 + x * t) (-a - 2) *
        (b + (-(a + b) + (b - a - 1) * x) * t + (1 - b) * x * t ^ 2)) = 0 := by
  have hpoly : Continuous (fun t : ℝ =>
      b + (-(a + b) + (b - a - 1) * x) * t + (1 - b) * x * t ^ 2) :=
    (continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_id.pow 2))
  have hint : IntervalIntegrable (fun t : ℝ =>
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
        Real.rpow (1 + x * t) (-a - 2) *
        (b + (-(a + b) + (b - a - 1) * x) * t + (1 - b) * x * t ^ 2)) volume 0 1 :=
    (intervalIntegrable_eulerKernel a b x (-a - 2) ha hb hx).mul_continuousOn
      hpoly.continuousOn
  obtain ⟨hcont, hzero, hone⟩ :=
    continuousOn_eulerFTCIntegrand_and_endpoints a b x ha hb hx
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont
    (fun t ht => hasDerivAt_eulerFTCIntegrand a b x t hx ht) hint
  exact hFTC.trans (sub_eq_zero.mpr (hone.trans hzero.symm))

end PaperFormalization.Internal
