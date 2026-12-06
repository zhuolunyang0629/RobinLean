module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperFormalization.Internal.EulerWeight
import PaperFormalization.Internal.EulerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A cutoff upper estimate for the normalized Euler integral

The actual weight mass cancels. The resulting coefficient is one and is
independent of the two weight parameters and of the scale parameter.
This is an ordinary internal estimate of the literal witness.
-/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

/-- Under the small-scale cutoff, the literal normalized witness
is bounded by the exact epsilon power times the radius. -/
theorem normalized_eulerKernel_le_epsilon_rpow_mul
    (a b ε r : ℝ) (ha : 0 < a) (hb : 1 ≤ b)
    (hε : 0 < ε) (hεsmall : ε < 1 / 4) (hr : 0 < r) :
    let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
        Real.rpow (1 + x * t) (-a)
    let D : ℝ := Y ((1 / 2 : ℝ) ^ 2 / ε)
    r * Y (r ^ 2 / ε) / D ≤ Real.rpow ε (-a) * r := by
  dsimp only
  let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
      Real.rpow (1 + x * t) (-a)
  let W : ℝ := ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1)
  let D : ℝ := Y ((1 / 2 : ℝ) ^ 2 / ε)
  let q : ℝ := 1 + (1 / 2 : ℝ) ^ 2 / ε
  change r * Y (r ^ 2 / ε) / D ≤ Real.rpow ε (-a) * r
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
  have hqmul : q * ε = ε + (1 / 2 : ℝ) ^ 2 := by
    dsimp only [q]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hε.ne']
  have hqle : q ≤ 1 / ε := by
    apply (le_div_iff₀ hε).2
    rw [hqmul]
    norm_num at ⊢
    linarith only [hεsmall]
  have hrecip : Real.rpow (1 / ε) a = Real.rpow ε (-a) := by
    simpa only [Real.rpow_eq_pow, one_div] using
      (Real.rpow_neg_eq_inv_rpow ε a).symm
  have hpower : Real.rpow q a ≤ Real.rpow ε (-a) := by
    rw [← hrecip]
    exact Real.rpow_le_rpow hqpos.le hqle ha.le
  calc
    r * Y (r ^ 2 / ε) / D = r * (Y (r ^ 2 / ε) / D) :=
      mul_div_assoc r (Y (r ^ 2 / ε)) D
    _ ≤ r * Real.rpow q a := mul_le_mul_of_nonneg_left hratio hr.le
    _ ≤ r * Real.rpow ε (-a) := mul_le_mul_of_nonneg_left hpower hr.le
    _ = Real.rpow ε (-a) * r := mul_comm _ _

end PaperFormalization.Internal
