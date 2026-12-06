module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperFormalization.Internal.EulerWeight
import PaperFormalization.Internal.EulerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A uniform linear bound for a normalized Euler integral

The mass of the weight cancels against the lower bound for the normalizing
integral. The remaining constant depends only on the positive scale parameter.
All functions below are literal local expressions, not chosen source objects.
-/

public section

open MeasureTheory

namespace PaperFormalization.Internal

/-- A normalized Euler integral is strictly below a linear function whose
coefficient is independent of both weight parameters. -/
theorem normalized_eulerKernel_lt_linear
    (a b ε r : ℝ) (ha : 0 < a) (ha_half : a ≤ 1 / 2)
    (hb : 1 ≤ b) (hε : 0 < ε) (hr : 0 < r) :
    let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
        Real.rpow (1 + x * t) (-a)
    let D : ℝ := Y ((1 / 2 : ℝ) ^ 2 / ε)
    r * Y (r ^ 2 / ε) / D < (1 + Real.sqrt (1 + 1 / (4 * ε))) * r := by
  dsimp only
  let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
      Real.rpow (1 + x * t) (-a)
  let W : ℝ := ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1)
  let D : ℝ := Y ((1 / 2 : ℝ) ^ 2 / ε)
  let q : ℝ := 1 + (1 / 2 : ℝ) ^ 2 / ε
  change r * Y (r ^ 2 / ε) / D < (1 + Real.sqrt (1 + 1 / (4 * ε))) * r
  have hWpos : 0 < W := integral_rpow_mul_one_sub_rpow_pos a b ha hb
  have hRnonneg : 0 ≤ (1 / 2 : ℝ) ^ 2 / ε :=
    div_nonneg (sq_nonneg (1 / 2 : ℝ)) hε.le
  have hrnonneg : 0 ≤ r ^ 2 / ε := div_nonneg (sq_nonneg r) hε.le
  have hq_one : 1 ≤ q := le_add_of_nonneg_right hRnonneg
  have hqpos : 0 < q := zero_lt_one.trans_le hq_one
  have hDbounds := integral_eulerKernel_bounds a b (-a) ((1 / 2 : ℝ) ^ 2 / ε)
    ha hb (neg_nonpos.mpr ha.le) hRnonneg
  change Real.rpow q (-a) * W ≤ D ∧ D ≤ W at hDbounds
  have hYbounds := integral_eulerKernel_bounds a b (-a) (r ^ 2 / ε)
    ha hb (neg_nonpos.mpr ha.le) hrnonneg
  change Real.rpow (1 + r ^ 2 / ε) (-a) * W ≤ Y (r ^ 2 / ε) ∧
    Y (r ^ 2 / ε) ≤ W at hYbounds
  have hDpos : 0 < D :=
    (mul_pos (Real.rpow_pos_of_pos hqpos (-a)) hWpos).trans_le hDbounds.1
  have hcancel : Real.rpow q a * Real.rpow q (-a) = 1 := by
    simpa only [Real.rpow_eq_pow, add_neg_cancel, Real.rpow_zero] using
      (Real.rpow_add hqpos a (-a)).symm
  have hWle : W ≤ Real.rpow q a * D := by
    have hscaled := mul_le_mul_of_nonneg_left hDbounds.1 (Real.rpow_nonneg hqpos.le a)
    simp only [Real.rpow_eq_pow] at hscaled hcancel ⊢
    simpa only [← mul_assoc, hcancel, one_mul] using hscaled
  have hratio : Y (r ^ 2 / ε) / D ≤ Real.rpow q a :=
    (div_le_iff₀ hDpos).2 (hYbounds.2.trans hWle)
  have hpower : Real.rpow q a ≤ Real.sqrt q := by
    simpa only [Real.rpow_eq_pow, Real.sqrt_eq_rpow] using
      Real.rpow_le_rpow_of_exponent_le hq_one ha_half
  have hq_formula : q = 1 + 1 / (4 * ε) := by
    dsimp only [q]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  calc
    r * Y (r ^ 2 / ε) / D = r * (Y (r ^ 2 / ε) / D) :=
      mul_div_assoc r (Y (r ^ 2 / ε)) D
    _ ≤ r * Real.rpow q a := mul_le_mul_of_nonneg_left hratio hr.le
    _ ≤ r * Real.sqrt q := mul_le_mul_of_nonneg_left hpower hr.le
    _ = Real.sqrt q * r := mul_comm _ _
    _ < (1 + Real.sqrt q) * r :=
      mul_lt_mul_of_pos_right (by linarith only) hr
    _ = (1 + Real.sqrt (1 + 1 / (4 * ε))) * r := by rw [hq_formula]

end PaperFormalization.Internal
