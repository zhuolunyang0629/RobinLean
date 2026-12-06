module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Section7MainCritArith

Real arithmetic for the critical case (`γ = 1`) of Theorem 1.2: `|log(ε/R²)| ≥ |log ε|/2` for `ε < R⁴` (`R ≤ 1`), the
fibre-point lower bound `|V(t)| ≥ (c₀c₃/2) √ε |log ε|` from `V₁(√ε′) ≥ c₃ √ε′ |log ε′|` (`ε′ = ε/R²`) and the
extraction `c₀ |V₁| ≤ |V(t)|`, and the conversion to `|log ε|` after division by `10√ε` (the two-leg path estimate). -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- `|log ε| / 2 ≤ |log (ε / R²)|` for `0 < R ≤ 1`, `0 < ε < R⁴`. -/
theorem section7_crit_log_half (R ε : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (hε : 0 < ε)
    (hε4 : ε < R ^ 4) :
    |Real.log ε| / 2 ≤ |Real.log (ε / R ^ 2)| := by
  have hR4 : R ^ 4 ≤ 1 := pow_le_one₀ hR.le hR1
  have hε1 : ε < 1 := lt_of_lt_of_le hε4 hR4
  have hlogε : Real.log ε < 0 := Real.log_neg hε hε1
  have hlogR : Real.log R ≤ 0 := Real.log_nonpos hR.le hR1
  have h4 : Real.log ε < 4 * Real.log R := by
    have h := Real.log_lt_log hε hε4
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hdiv : Real.log (ε / R ^ 2) = Real.log ε - 2 * Real.log R := by
    rw [Real.log_div hε.ne' (pow_pos hR 2).ne', Real.log_pow]
    push_cast
    ring
  rw [hdiv, abs_of_neg hlogε, abs_of_neg (by linarith)]
  linarith

/-- The fibre-point lower bound in the critical case. -/
theorem section7_crit_fibre_lower (R c₀ c₃ ε Vr Vt : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (hε : 0 < ε)
    (hε4 : ε < R ^ 4) (hc₀ : 0 < c₀) (hc₃ : 0 < c₃)
    (hlow : c₃ * Real.sqrt (ε / R ^ 2) * |Real.log (ε / R ^ 2)| ≤ Vr)
    (hext : c₀ * |Vr| ≤ |Vt|) :
    c₀ * c₃ / 2 * (Real.sqrt ε * |Real.log ε|) ≤ |Vt| := by
  have hR2 : R ^ 2 ≤ 1 := pow_le_one₀ hR.le hR1
  have hR2p : 0 < R ^ 2 := pow_pos hR 2
  have hεle : ε ≤ ε / R ^ 2 := by
    rw [le_div_iff₀ hR2p]
    nlinarith
  have hsq : Real.sqrt ε ≤ Real.sqrt (ε / R ^ 2) := Real.sqrt_le_sqrt hεle
  have hlog := section7_crit_log_half R ε hR hR1 hε hε4
  have hs0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hl0 : 0 ≤ |Real.log ε| := abs_nonneg _
  have hprod : Real.sqrt ε * (|Real.log ε| / 2) ≤
      Real.sqrt (ε / R ^ 2) * |Real.log (ε / R ^ 2)| :=
    mul_le_mul hsq hlog (by positivity) (Real.sqrt_nonneg _)
  have h1 : c₃ * (Real.sqrt ε * (|Real.log ε| / 2)) ≤ Vr := by
    calc c₃ * (Real.sqrt ε * (|Real.log ε| / 2))
        ≤ c₃ * (Real.sqrt (ε / R ^ 2) * |Real.log (ε / R ^ 2)|) :=
          mul_le_mul_of_nonneg_left hprod hc₃.le
      _ = c₃ * Real.sqrt (ε / R ^ 2) * |Real.log (ε / R ^ 2)| := by ring
      _ ≤ Vr := hlow
  have h2 : c₀ * (c₃ * (Real.sqrt ε * (|Real.log ε| / 2))) ≤ c₀ * |Vr| :=
    mul_le_mul_of_nonneg_left (h1.trans (le_abs_self Vr)) hc₀.le
  calc c₀ * c₃ / 2 * (Real.sqrt ε * |Real.log ε|)
      = c₀ * (c₃ * (Real.sqrt ε * (|Real.log ε| / 2))) := by ring
    _ ≤ c₀ * |Vr| := h2
    _ ≤ |Vt| := hext

/-- PATH conversion (CRIT): `(c/2) √ε |log ε| ≤ X` gives `|log ε| / (20/c) ≤ X / (10√ε)`. -/
theorem section7_crit_final (c ε X : ℝ) (hε : 0 < ε)
    (hX : c / 2 * (Real.sqrt ε * |Real.log ε|) ≤ X) :
    1 / (20 / c) * |Real.log ε| ≤ X / (10 * Real.sqrt ε) := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  rw [le_div_iff₀ (by positivity)]
  calc 1 / (20 / c) * |Real.log ε| * (10 * Real.sqrt ε)
      = c / 2 * (Real.sqrt ε * |Real.log ε|) := by rw [one_div_div]; ring
    _ ≤ X := hX

end PaperFormalization.Internal

end
