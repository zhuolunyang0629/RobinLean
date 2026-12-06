module

public import PaperFormalization.Internal.Section7MainStatementsRadial
public import PaperFormalization.Internal.Section7MainStep34Aux

/-! # STEP34-C (Section7MainStep34Crit)

`section7_t7_step34_crit : t7_step34_crit_statement`: evaluation of the critical-case expansion at `r = √ε`. -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- `log(ε + 1/4) − log(ε + ε) ≥ |log ε| − log 8` for `0 < ε < 1`. -/
theorem section7_step34_log_diff {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    |Real.log ε| - Real.log 8 ≤ Real.log (ε + 1 / 4) - Real.log (ε + ε) := by
  have hlog : Real.log ε < 0 := Real.log_neg hε hε1
  have h1 : Real.log (1 / 4 : ℝ) ≤ Real.log (ε + 1 / 4) :=
    Real.log_le_log (by norm_num) (by linarith)
  have h2 : Real.log (ε + ε) = Real.log 2 + Real.log ε := by
    rw [← two_mul, Real.log_mul (by norm_num) hε.ne']
  have h3 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring
  have h4 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; push_cast; ring
  rw [abs_of_neg hlog]
  linarith

/-- Pointwise lower bound at `r = √ε`, with `s = s₁/D`, `s' = s₀/D`. -/
theorem section7_step34_crit_pointwise {s' s C₂ C₁ β ε V₀ L : ℝ} (hs' : 0 < s') (hss : s' ≤ s)
    (hεle : ε ≤ 1 / 8) (hε : 0 < ε) (hβ : 0 < β) (hCC : |C₁| ≤ C₂)
    (hL : |Real.log ε| - Real.log 8 ≤ L) (hLnn : 0 ≤ |Real.log ε| - Real.log 8)
    (hV : |V₀ - C₁ * Real.sqrt ε - s * Real.sqrt ε * L| ≤ C₂ * Real.sqrt ε ^ (1 + β)) :
    Real.sqrt ε * (s' * (|Real.log ε| - Real.log 8) - 2 * C₂) ≤ V₀ := by
  have hs0 : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hs1 : Real.sqrt ε ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hpow : Real.sqrt ε ^ (1 + β) ≤ Real.sqrt ε := by
    calc Real.sqrt ε ^ (1 + β) ≤ Real.sqrt ε ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
      _ = Real.sqrt ε := Real.rpow_one _
  have hC2 : 0 ≤ C₂ := (abs_nonneg _).trans hCC
  have hCs : |C₁ * Real.sqrt ε| ≤ C₂ * Real.sqrt ε := by
    rw [abs_mul, abs_of_pos hs0]; exact mul_le_mul_of_nonneg_right hCC hs0.le
  have hs : 0 ≤ s := hs'.le.trans hss
  have a1 : s' * (|Real.log ε| - Real.log 8) ≤ s * L :=
    mul_le_mul hss hL hLnn hs
  have h1 : Real.sqrt ε * (s' * (|Real.log ε| - Real.log 8)) ≤ Real.sqrt ε * (s * L) :=
    mul_le_mul_of_nonneg_left a1 hs0.le
  have h2 := abs_le.1 hV
  have h3 := abs_le.1 hCs
  have h4 : C₂ * Real.sqrt ε ^ (1 + β) ≤ C₂ * Real.sqrt ε := mul_le_mul_of_nonneg_left hpow hC2
  have e : Real.sqrt ε * (s' * (|Real.log ε| - Real.log 8) - 2 * C₂)
      = Real.sqrt ε * (s' * (|Real.log ε| - Real.log 8)) - 2 * (C₂ * Real.sqrt ε) := by ring
  have e2 : s * Real.sqrt ε * L = Real.sqrt ε * (s * L) := by ring
  rw [e]
  linarith [h2.1, h3.1, h3.2]

/-- STEP34-C: critical-case evaluation at `√ε`. -/
theorem section7_t7_step34_crit : t7_step34_crit_statement := by
  intro n hn C₂ β s₀ hC₂ hβ hs₀
  have hD : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  set P : ℝ := s₀ / (2 * ((n : ℝ) + 1)) with hPdef
  have hP : 0 < P := by positivity
  set M : ℝ := 2 * Real.log 8 + 4 * C₂ / P with hMdef
  have hl8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hM : 0 ≤ M := by positivity
  refine ⟨min (1 / 8) (Real.exp (-M)), P / 2, lt_min (by norm_num) (Real.exp_pos _),
    by positivity, ?_⟩
  intro ε hε hεε₀ V s₁ C₁ hs₁ hC₁ hV
  have hε8 : ε < 1 / 8 := lt_of_lt_of_le hεε₀ (min_le_left _ _)
  have hεe : ε < Real.exp (-M) := lt_of_lt_of_le hεε₀ (min_le_right _ _)
  have hlogε : Real.log ε < -M := by
    have := Real.log_lt_log hε hεe
    rwa [Real.log_exp] at this
  have habs : M < |Real.log ε| := by
    rw [abs_of_neg (by linarith)]; linarith
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hr : Real.sqrt ε ∈ Set.Ioc 0 (1 / 2 : ℝ) :=
    ⟨hs, Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩⟩
  have hv := hV _ hr
  rw [Real.sq_sqrt hε.le] at hv
  have hPs : P ≤ s₁ / (2 * ((n : ℝ) + 1)) := div_le_div_of_nonneg_right hs₁ hD.le
  have hdiff := section7_step34_log_diff hε (by linarith)
  have hLnn : 0 ≤ |Real.log ε| - Real.log 8 := by
    have : 0 ≤ 4 * C₂ / P := by positivity
    linarith
  have key := section7_step34_crit_pointwise hP hPs hε8.le hε hβ hC₁ hdiff hLnn hv
  have hPM : P * M = 2 * P * Real.log 8 + 4 * C₂ := by
    rw [hMdef]; field_simp
  have h5 : 2 * P * Real.log 8 + 4 * C₂ ≤ P * |Real.log ε| := by
    rw [← hPM]; exact mul_le_mul_of_nonneg_left habs.le hP.le
  calc P / 2 * Real.sqrt ε * |Real.log ε|
      = Real.sqrt ε * (P * (|Real.log ε| - Real.log 8) - 2 * C₂) -
        Real.sqrt ε * (P / 2 * |Real.log ε| - P * Real.log 8 - 2 * C₂) := by ring
    _ ≤ Real.sqrt ε * (P * (|Real.log ε| - Real.log 8) - 2 * C₂) := by
        have : 0 ≤ Real.sqrt ε * (P / 2 * |Real.log ε| - P * Real.log 8 - 2 * C₂) :=
          mul_nonneg hs.le (by linarith)
        linarith
    _ ≤ V (Real.sqrt ε) := key

end PaperFormalization.Internal

end
