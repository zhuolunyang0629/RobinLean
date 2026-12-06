module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperFormalization.Internal.EulerWeight
import PaperFormalization.Internal.EulerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A uniform inner-radius lower estimate for the Euler numerator

The weight mass is retained explicitly so it can cancel against the
normalizing denominator in the subsequent witness estimate.
-/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

/-- Inside four square roots of the scale, the literal Euler numerator
is at least the weight mass divided by sqrt(17). -/
theorem integral_eulerKernel_inner_lower
    (a b ε r : ℝ) (ha : 0 < a) (ha_half : a ≤ 1 / 2) (hb : 1 ≤ b)
    (hε : 0 < ε) (hr : 0 < r) (hrinner : r < 4 * Real.sqrt ε) :
    let W : ℝ := ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1)
    W / Real.sqrt 17 ≤ ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
        Real.rpow (1 + (r ^ 2 / ε) * t) (-a) := by
  dsimp only
  let W : ℝ := ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1)
  have hW : 0 < W := integral_rpow_mul_one_sub_rpow_pos a b ha hb
  have hs := Real.sq_sqrt hε.le
  have hsq : r ^ 2 < (4 * Real.sqrt ε) ^ 2 :=
    (sq_lt_sq₀ hr.le (mul_nonneg (by norm_num) (Real.sqrt_nonneg ε))).2 hrinner
  have hx : 0 ≤ r ^ 2 / ε := div_nonneg (sq_nonneg r) hε.le
  have hxlt : r ^ 2 / ε < 16 := by
    apply (div_lt_iff₀ hε).2
    nlinarith only [hsq, hs]
  have hbase : 0 < 1 + r ^ 2 / ε := add_pos_of_pos_of_nonneg zero_lt_one hx
  have hbasele : 1 + r ^ 2 / ε ≤ 17 := by linarith only [hxlt]
  have hpow_base : Real.rpow 17 (-a) ≤ Real.rpow (1 + r ^ 2 / ε) (-a) :=
    Real.rpow_le_rpow_of_nonpos hbase hbasele (neg_nonpos.mpr ha.le)
  have hpow_exp : Real.rpow 17 (-(1 / 2 : ℝ)) ≤ Real.rpow 17 (-a) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 17)
      (neg_le_neg ha_half)
  have hpow_sqrt : Real.rpow 17 (-(1 / 2 : ℝ)) = (Real.sqrt 17)⁻¹ := by
    simp only [Real.rpow_eq_pow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 17),
      Real.sqrt_eq_rpow]
  have hbnd := (integral_eulerKernel_bounds a b (-a) (r ^ 2 / ε)
    ha hb (neg_nonpos.mpr ha.le) hx).1
  calc
    W / Real.sqrt 17 = Real.rpow 17 (-(1 / 2 : ℝ)) * W := by
      rw [hpow_sqrt, div_eq_mul_inv, mul_comm]
    _ ≤ Real.rpow (1 + r ^ 2 / ε) (-a) * W :=
      mul_le_mul_of_nonneg_right (hpow_exp.trans hpow_base) hW.le
    _ ≤ _ := hbnd

end PaperFormalization.Internal
