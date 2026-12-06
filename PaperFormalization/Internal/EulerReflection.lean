module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperFormalization.Internal.EulerWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reflection and a pointwise envelope for an Euler weight

Reflection is handled by interval change of variables. The pointwise comparison
is restricted to the open interval, where both power bases are strictly positive.
No continuity at a singular endpoint is asserted.
-/

set_option autoImplicit false

public section

open MeasureTheory Set

namespace PaperFormalization.Internal

/-- Reflection preserves integrability of the literal Euler weight. -/
theorem intervalIntegrable_reflected_eulerWeight
    (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b) :
    let w : ℝ → ℝ := fun t =>
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1)
    IntervalIntegrable (fun t => w (1 - t)) volume 0 1 := by
  dsimp only
  simpa only [sub_zero, sub_self] using
    ((intervalIntegrable_rpow_mul_one_sub_rpow a b ha hb).comp_sub_left 1).symm

/-- Reflection about the midpoint preserves the interval integral of the weight. -/
theorem integral_reflected_eulerWeight (a b : ℝ) :
    let w : ℝ → ℝ := fun t =>
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1)
    (∫ t in (0 : ℝ)..1, w (1 - t)) = ∫ t in (0 : ℝ)..1, w t := by
  dsimp only
  simpa only [sub_self, sub_zero] using
    (intervalIntegral.integral_comp_sub_left
      (fun t : ℝ => Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1))
      (a := (0 : ℝ)) (b := (1 : ℝ)) 1)

/-- The extra negative power is bounded by a fixed multiple of the weight and
its reflection. Both halves of the open unit interval are included. -/
theorem eulerWeight_mul_rpow_neg_le_reflected
    (a b t : ℝ) (ha : 0 < a) (ha_half : a < 1 / 2) (hb : 1 ≤ b)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    let w : ℝ → ℝ := fun s =>
      Real.rpow s (b - 1) * Real.rpow (1 - s) (a - 1)
    w t * Real.rpow t (-a) ≤ Real.rpow 2 (a + b) * (w t + w (1 - t)) := by
  dsimp only
  let w : ℝ → ℝ := fun s =>
    Real.rpow s (b - 1) * Real.rpow (1 - s) (a - 1)
  change w t * Real.rpow t (-a) ≤ Real.rpow 2 (a + b) * (w t + w (1 - t))
  have hs : 0 < 1 - t := sub_pos.mpr ht.2
  have hreflect : 1 - (1 - t) = t := by ring
  have hw : 0 ≤ w t :=
    mul_nonneg (Real.rpow_nonneg ht.1.le (b - 1))
      (Real.rpow_nonneg hs.le (a - 1))
  have hwr : 0 ≤ w (1 - t) := by
    dsimp only [w]
    rw [hreflect]
    exact mul_nonneg (Real.rpow_nonneg hs.le (b - 1))
      (Real.rpow_nonneg ht.1.le (a - 1))
  have hC : 0 ≤ Real.rpow 2 (a + b) := Real.rpow_nonneg (by norm_num) _
  have hhalf (z : ℝ) : Real.rpow (1 / 2 : ℝ) z = Real.rpow 2 (-z) := by
    simpa only [Real.rpow_eq_pow, one_div] using
      (Real.rpow_neg_eq_inv_rpow (2 : ℝ) z).symm
  by_cases hthalf : (1 / 2 : ℝ) ≤ t
  · have hfactor : Real.rpow t (-a) ≤ Real.rpow 2 (a + b) := by
      calc
        Real.rpow t (-a) ≤ Real.rpow (1 / 2 : ℝ) (-a) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hthalf (neg_nonpos.mpr ha.le)
        _ = Real.rpow 2 a := by rw [hhalf, neg_neg]
        _ ≤ Real.rpow 2 (a + b) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (le_add_of_nonneg_right (zero_le_one.trans hb))
    calc
      w t * Real.rpow t (-a) ≤ w t * Real.rpow 2 (a + b) :=
        mul_le_mul_of_nonneg_left hfactor hw
      _ = Real.rpow 2 (a + b) * w t := mul_comm _ _
      _ ≤ Real.rpow 2 (a + b) * (w t + w (1 - t)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hwr) hC
  · have ht_half : t ≤ (1 / 2 : ℝ) := (lt_of_not_ge hthalf).le
    have hs_half : (1 / 2 : ℝ) ≤ 1 - t := by linarith only [ht_half]
    have hba : 0 ≤ b - 2 * a := by linarith only [ha_half, hb]
    have hab : a - b ≤ 0 := by linarith only [ha_half, hb]
    have ht_factor : Real.rpow t (b - 2 * a) ≤ 1 :=
      Real.rpow_le_one ht.1.le ht.2.le hba
    have hs_factor : Real.rpow (1 - t) (a - b) ≤ Real.rpow 2 (a + b) := by
      calc
        Real.rpow (1 - t) (a - b) ≤ Real.rpow (1 / 2 : ℝ) (a - b) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hs_half hab
        _ = Real.rpow 2 (b - a) := by
          rw [hhalf]
          congr 1 <;> ring
        _ ≤ Real.rpow 2 (a + b) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [ha])
    have ht_combine :
        Real.rpow t (a - 1) * Real.rpow t (b - 2 * a) =
          Real.rpow t (b - 1) * Real.rpow t (-a) := by
      simp only [Real.rpow_eq_pow]
      rw [← Real.rpow_add ht.1, ← Real.rpow_add ht.1]
      congr 1 <;> ring
    have hs_combine :
        Real.rpow (1 - t) (b - 1) * Real.rpow (1 - t) (a - b) =
          Real.rpow (1 - t) (a - 1) := by
      simp only [Real.rpow_eq_pow]
      rw [← Real.rpow_add hs]
      congr 1 <;> ring
    have hidentity : w t * Real.rpow t (-a) =
        w (1 - t) * Real.rpow t (b - 2 * a) * Real.rpow (1 - t) (a - b) := by
      dsimp only [w]
      rw [hreflect]
      calc
        _ = (Real.rpow t (b - 1) * Real.rpow t (-a)) *
            Real.rpow (1 - t) (a - 1) := by ring
        _ = (Real.rpow t (a - 1) * Real.rpow t (b - 2 * a)) *
            (Real.rpow (1 - t) (b - 1) * Real.rpow (1 - t) (a - b)) := by
          rw [ht_combine, hs_combine]
        _ = _ := by ring
    have hproduct :
        Real.rpow t (b - 2 * a) * Real.rpow (1 - t) (a - b) ≤
          Real.rpow 2 (a + b) := by
      calc
        _ ≤ 1 * Real.rpow (1 - t) (a - b) :=
          mul_le_mul_of_nonneg_right ht_factor (Real.rpow_nonneg hs.le (a - b))
        _ ≤ Real.rpow 2 (a + b) := by simpa only [one_mul] using hs_factor
    calc
      w t * Real.rpow t (-a) =
          w (1 - t) * (Real.rpow t (b - 2 * a) * Real.rpow (1 - t) (a - b)) := by
        rw [hidentity]
        ring
      _ ≤ w (1 - t) * Real.rpow 2 (a + b) :=
        mul_le_mul_of_nonneg_left hproduct hwr
      _ = Real.rpow 2 (a + b) * w (1 - t) := mul_comm _ _
      _ ≤ Real.rpow 2 (a + b) * (w t + w (1 - t)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hw) hC

end PaperFormalization.Internal
