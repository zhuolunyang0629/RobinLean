module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperFormalization.Internal.EulerWeight
import PaperFormalization.Internal.EulerKernel
import PaperFormalization.Internal.EulerReflection
import Mathlib.Tactic.Ring

/-!
# A decay estimate for a literal Euler integral

The reflected weight envelope is integrable despite possible endpoint
singularities. Integration of an open-interval comparison gives the complete
generic estimate without assuming integrability or the estimate itself.
-/

set_option autoImplicit false

public section

open MeasureTheory Set

namespace PaperFormalization.Internal

/-- The negative affine power is dominated by a reflected weight envelope on
the open interval, with its full parameter dependence displayed. -/
theorem eulerKernel_le_reflected_eulerWeight
    (a b x t : ℝ) (ha : 0 < a) (ha_half : a < 1 / 2) (hb : 1 ≤ b)
    (hx : 0 < x) (ht : t ∈ Ioo (0 : ℝ) 1) :
    let w : ℝ → ℝ := fun s =>
      Real.rpow s (b - 1) * Real.rpow (1 - s) (a - 1)
    w t * Real.rpow (1 + x * t) (-a) ≤
      Real.rpow 2 (a + b) * Real.rpow x (-a) * (w t + w (1 - t)) := by
  dsimp only
  let w : ℝ → ℝ := fun s =>
    Real.rpow s (b - 1) * Real.rpow (1 - s) (a - 1)
  change w t * Real.rpow (1 + x * t) (-a) ≤
    Real.rpow 2 (a + b) * Real.rpow x (-a) * (w t + w (1 - t))
  have hw : 0 ≤ w t :=
    mul_nonneg (Real.rpow_nonneg ht.1.le (b - 1))
      (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) (a - 1))
  have hpower : Real.rpow (1 + x * t) (-a) ≤ Real.rpow (x * t) (-a) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hx ht.1)
      (le_add_of_nonneg_left zero_le_one) (neg_nonpos.mpr ha.le)
  have hsplit : Real.rpow (x * t) (-a) = Real.rpow x (-a) * Real.rpow t (-a) :=
    Real.mul_rpow hx.le ht.1.le
  have hweight : w t * Real.rpow t (-a) ≤
      Real.rpow 2 (a + b) * (w t + w (1 - t)) :=
    eulerWeight_mul_rpow_neg_le_reflected a b t ha ha_half hb ht
  calc
    w t * Real.rpow (1 + x * t) (-a) ≤ w t * Real.rpow (x * t) (-a) :=
      mul_le_mul_of_nonneg_left hpower hw
    _ = Real.rpow x (-a) * (w t * Real.rpow t (-a)) := by rw [hsplit]; ring
    _ ≤ Real.rpow x (-a) * (Real.rpow 2 (a + b) * (w t + w (1 - t))) :=
      mul_le_mul_of_nonneg_left hweight (Real.rpow_nonneg hx.le (-a))
    _ = Real.rpow 2 (a + b) * Real.rpow x (-a) * (w t + w (1 - t)) := by ring

/-- The literal Euler integral has a uniform power decay bound relative to
the mass of its weight; every integrability premise is supplied in the proof. -/
theorem integral_eulerKernel_le_rpow_mul_mass
    (a b x : ℝ) (ha : 0 < a) (ha_half : a < 1 / 2) (hb : 1 ≤ b)
    (hx : 0 < x) :
    let W : ℝ := ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1)
    let Y : ℝ → ℝ := fun z => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
        Real.rpow (1 + z * t) (-a)
    Y x ≤ 2 * Real.rpow 2 (a + b) * Real.rpow x (-a) * W := by
  dsimp only
  let w : ℝ → ℝ := fun t =>
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1)
  have hwint : IntervalIntegrable w volume 0 1 :=
    intervalIntegrable_rpow_mul_one_sub_rpow a b ha hb
  have hrint : IntervalIntegrable (fun t => w (1 - t)) volume 0 1 :=
    intervalIntegrable_reflected_eulerWeight a b ha hb
  have hrefl : (∫ t in (0 : ℝ)..1, w (1 - t)) = ∫ t in (0 : ℝ)..1, w t :=
    integral_reflected_eulerWeight a b
  have hkint : IntervalIntegrable
      (fun t => w t * Real.rpow (1 + x * t) (-a)) volume 0 1 :=
    intervalIntegrable_eulerKernel a b x (-a) ha hb (neg_one_lt_zero.trans hx)
  have henvint : IntervalIntegrable
      (fun t => Real.rpow 2 (a + b) * Real.rpow x (-a) * (w t + w (1 - t)))
      volume 0 1 :=
    (hwint.add hrint).const_mul (Real.rpow 2 (a + b) * Real.rpow x (-a))
  have hcompare := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hkint henvint
    (fun t ht => eulerKernel_le_reflected_eulerWeight a b x t ha ha_half hb hx ht)
  change (∫ t in (0 : ℝ)..1, w t * Real.rpow (1 + x * t) (-a)) ≤
    2 * Real.rpow 2 (a + b) * Real.rpow x (-a) * ∫ t in (0 : ℝ)..1, w t
  calc
    _ ≤ ∫ t in (0 : ℝ)..1,
        Real.rpow 2 (a + b) * Real.rpow x (-a) * (w t + w (1 - t)) := hcompare
    _ = 2 * Real.rpow 2 (a + b) * Real.rpow x (-a) * ∫ t in (0 : ℝ)..1, w t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hwint hrint, hrefl]
      ring

end PaperFormalization.Internal
