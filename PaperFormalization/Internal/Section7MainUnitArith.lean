module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Section7MainUnitArith

Arithmetic for the unit assembly: combining the small-ε bound (constant `C`, range `ε < ε₀`) with a baseline
`1 ≤ S` on the large range, after enlarging the constant. -/

set_option autoImplicit false

public section

open scoped ENNReal

namespace PaperFormalization.Internal

/-- Combination of the two ε-ranges, for a nonnegative profile `g` bounded by `M` on `[ε₀, 1/4)`. -/
theorem section7_unit_combine (g : ℝ → ℝ) (ε₀ C M ε : ℝ) (S : ENNReal) (hC : 0 < C)
    (hg0 : 0 ≤ g ε) (hgM : ε₀ ≤ ε → g ε ≤ M)
    (h1 : ε < ε₀ → ENNReal.ofReal (1 / C * g ε) ≤ S) (h2 : ENNReal.ofReal 1 ≤ S) :
    ENNReal.ofReal (1 / (C + |M|) * g ε) ≤ S := by
  have hC' : 0 < C + |M| := by positivity
  by_cases hε : ε < ε₀
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h1 hε)
    have : 1 / (C + |M|) ≤ 1 / C := one_div_le_one_div_of_le hC (by linarith [abs_nonneg M])
    exact mul_le_mul_of_nonneg_right this hg0
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) h2
    have hM := hgM (not_lt.1 hε)
    have : g ε ≤ C + |M| := by linarith [le_abs_self M]
    rw [one_div, inv_mul_le_iff₀ hC']
    linarith

/-- The profile `|log ε|` is bounded by `|log ε₀|` on `[ε₀, 1)`. -/
theorem section7_unit_log_le (ε₀ ε : ℝ) (h0 : 0 < ε₀) (h : ε₀ ≤ ε) (h1 : ε < 1) :
    |Real.log ε| ≤ |Real.log ε₀| := by
  have hε : 0 < ε := lt_of_lt_of_le h0 h
  rw [abs_of_neg (Real.log_neg hε h1)]
  have := Real.log_le_log h0 h
  linarith [neg_abs_le (Real.log ε₀)]

/-- The power profile `ε ^ p` is bounded by `ε₀ ^ p + 1` on `[ε₀, 1)`. -/
theorem section7_unit_rpow_le (ε₀ ε p : ℝ) (h0 : 0 < ε₀) (h : ε₀ ≤ ε) (h1 : ε < 1) :
    ε ^ p ≤ ε₀ ^ p + 1 := by
  have hε : 0 < ε := lt_of_lt_of_le h0 h
  rcases le_total 0 p with hp | hp
  · have := Real.rpow_le_one hε.le h1.le hp
    linarith [Real.rpow_pos_of_pos h0 p]
  · have := Real.rpow_le_rpow_of_nonpos h0 h hp
    linarith

end PaperFormalization.Internal

end
