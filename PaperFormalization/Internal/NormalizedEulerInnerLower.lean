module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperFormalization.Internal.EulerWeight
import PaperFormalization.Internal.EulerKernel
import PaperFormalization.Internal.EulerDecayBound
import PaperFormalization.Internal.EulerInnerLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A lower estimate for the normalized Euler witness

The numerator mass and denominator mass cancel. The remaining positive
coefficient depends only on a+b and will become dimension-only under the
literal source parameter identity.
-/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

/-- The inner-scale normalized lower bound, with no upper restriction on
epsilon and with the entire parameter dependence of the coefficient visible. -/
theorem normalized_eulerKernel_inner_lower
    (a b ε r : ℝ) (ha : 0 < a) (ha_half : a < 1 / 2) (hb : 1 ≤ b)
    (hε : 0 < ε) (hr : 0 < r) (hrinner : r < 4 * Real.sqrt ε) :
    let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
        Real.rpow (1 + x * t) (-a)
    let D : ℝ := Y ((1 / 2 : ℝ) ^ 2 / ε)
    (1 / (4 * Real.rpow 2 (a + b) * Real.sqrt 17)) * Real.rpow ε (-a) * r ≤
      r * Y (r ^ 2 / ε) / D := by
  dsimp only
  let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
      Real.rpow (1 + x * t) (-a)
  let W : ℝ := ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1)
  let x : ℝ := (1 / 2 : ℝ) ^ 2 / ε
  let D : ℝ := Y x
  let C : ℝ := Real.rpow 2 (a + b)
  let S : ℝ := Real.sqrt 17
  let k : ℝ := (1 / (4 * C * S)) * Real.rpow ε (-a)
  change k * r ≤ r * Y (r ^ 2 / ε) / D
  have hW : 0 < W := integral_rpow_mul_one_sub_rpow_pos a b ha hb
  have hx : 0 < x := div_pos (by norm_num) hε
  have hD : 0 < D := integral_eulerKernel_pos a b x (-a) ha hb
    (neg_one_lt_zero.trans hx)
  have hC : 0 < C := Real.rpow_pos_of_pos (by norm_num) (a + b)
  have hS : 0 < S := Real.sqrt_pos.mpr (by norm_num)
  have hk : 0 < k := mul_pos
    (one_div_pos.mpr (mul_pos (mul_pos (by norm_num) hC) hS))
    (Real.rpow_pos_of_pos hε (-a))
  have hDbound : D ≤ (2 * C * Real.rpow x (-a)) * W :=
    integral_eulerKernel_le_rpow_mul_mass a b x ha ha_half hb hx
  have hYbound : W / S ≤ Y (r ^ 2 / ε) :=
    integral_eulerKernel_inner_lower a b ε r ha ha_half.le hb hε hr hrinner
  have hprod : ε * x = (1 / 4 : ℝ) := by
    dsimp only [x]
    field_simp [hε.ne']
    <;> ring
  have hpowers : Real.rpow ε (-a) * Real.rpow x (-a) = Real.rpow (1 / 4 : ℝ) (-a) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.mul_rpow hε.le hx.le, hprod]
  have hquarter_power : Real.rpow (1 / 4 : ℝ) (-a) ≤ 2 := by
    calc
      Real.rpow (1 / 4 : ℝ) (-a) ≤ Real.rpow (1 / 4 : ℝ) (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          (neg_le_neg ha_half.le)
      _ = 2 := by
        simp only [Real.rpow_eq_pow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        rw [← Real.sqrt_eq_rpow]
        norm_num
        exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have hscale : k * (2 * C * Real.rpow x (-a)) ≤ S⁻¹ := by
    calc
      k * (2 * C * Real.rpow x (-a)) =
          (Real.rpow ε (-a) * Real.rpow x (-a)) / (2 * S) := by
        dsimp only [k]
        field_simp [hC.ne', hS.ne']
        <;> ring
      _ = Real.rpow (1 / 4 : ℝ) (-a) / (2 * S) := by rw [hpowers]
      _ ≤ 2 / (2 * S) :=
        div_le_div_of_nonneg_right hquarter_power (mul_nonneg (by norm_num) hS.le)
      _ = S⁻¹ := by
        field_simp [hS.ne']
        <;> ring
  have hkD : k * D ≤ Y (r ^ 2 / ε) := by
    calc
      k * D ≤ k * ((2 * C * Real.rpow x (-a)) * W) :=
        mul_le_mul_of_nonneg_left hDbound hk.le
      _ = (k * (2 * C * Real.rpow x (-a))) * W := by ring
      _ ≤ S⁻¹ * W := mul_le_mul_of_nonneg_right hscale hW.le
      _ = W / S := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ Y (r ^ 2 / ε) := hYbound
  have hratio : k ≤ Y (r ^ 2 / ε) / D := (le_div_iff₀ hD).2 hkD
  calc
    k * r ≤ (Y (r ^ 2 / ε) / D) * r := mul_le_mul_of_nonneg_right hratio hr.le
    _ = r * Y (r ^ 2 / ε) / D := by ring

end PaperFormalization.Internal
