module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Section7MainDilBConst

The dilation constants of Theorem 1.2: the constant arithmetic of the dilation `x ↦ μx`:
`|log ε| ≤ (1 + |log μ|/log 4)·|log(με)|` for `με < 1/4`, the transfer of the two lower bounds with
`C = C′·M`, and the radius identity `μ·(c′/√μ)·√ε = c′·√(με)`. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

theorem section7_dilB_log_le (μ ε : ℝ) (hμ : 0 < μ) (hε : 0 < ε) (h : μ * ε < 1 / 4) :
    |Real.log ε| ≤ (1 + |Real.log μ| / Real.log 4) * |Real.log (μ * ε)| := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hme : 0 < μ * ε := mul_pos hμ hε
  have hlog : Real.log (μ * ε) < -Real.log 4 := by
    rw [← Real.log_inv]; exact Real.log_lt_log hme (by norm_num at h ⊢; linarith)
  have habs : |Real.log (μ * ε)| = -Real.log (μ * ε) := abs_of_neg (by linarith)
  have hsplit : Real.log ε = Real.log (μ * ε) - Real.log μ := by
    rw [Real.log_mul hμ.ne' hε.ne']; ring
  have hq : |Real.log μ| ≤ |Real.log μ| / Real.log 4 * |Real.log (μ * ε)| := by
    rw [habs, div_mul_eq_mul_div, le_div_iff₀ h4]; nlinarith [abs_nonneg (Real.log μ)]
  calc |Real.log ε| ≤ |Real.log (μ * ε)| + |Real.log μ| := by rw [hsplit]; exact abs_sub _ _
    _ ≤ |Real.log (μ * ε)| + |Real.log μ| / Real.log 4 * |Real.log (μ * ε)| := by linarith [hq]
    _ = _ := by ring

theorem section7_dilB_crit_const (μ ε C' : ℝ) (hμ : 0 < μ) (hε : 0 < ε) (h : μ * ε < 1 / 4)
    (hC' : 0 < C') (M : ℝ) (hM : 1 + |Real.log μ| / Real.log 4 ≤ M) :
    1 / (C' * M) * |Real.log ε| ≤ 1 / C' * |Real.log (μ * ε)| := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hK : 1 ≤ 1 + |Real.log μ| / Real.log 4 := by
    have : 0 ≤ |Real.log μ| / Real.log 4 := div_nonneg (abs_nonneg _) h4.le
    linarith
  have hMp : 0 < M := by linarith
  have hl := section7_dilB_log_le μ ε hμ hε h
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (mul_pos hC' hMp)]
  have : 1 / C' * |Real.log (μ * ε)| * (C' * M) = M * |Real.log (μ * ε)| := by
    field_simp
  rw [this]
  calc |Real.log ε| ≤ (1 + |Real.log μ| / Real.log 4) * |Real.log (μ * ε)| := hl
    _ ≤ M * |Real.log (μ * ε)| := mul_le_mul_of_nonneg_right hM (abs_nonneg _)

theorem section7_dilB_super_const (μ ε C' p : ℝ) (hμ : 0 < μ) (hε : 0 < ε) (hC' : 0 < C')
    (M : ℝ) (hM : μ ^ (-p) ≤ M) :
    1 / (C' * M) * ε ^ p ≤ 1 / C' * (μ * ε) ^ p := by
  have hp : 0 < μ ^ p := Real.rpow_pos_of_pos hμ p
  have hM' : (μ ^ p)⁻¹ ≤ M := by rwa [← Real.rpow_neg hμ.le]
  have hMp : 0 < M := lt_of_lt_of_le (inv_pos.2 hp) hM'
  have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  rw [Real.mul_rpow hμ.le hε.le]
  have key : 1 / (C' * M) ≤ 1 / C' * μ ^ p := by
    rw [div_le_iff₀ (mul_pos hC' hMp)]
    have : 1 / C' * μ ^ p * (C' * M) = μ ^ p * M := by field_simp
    rw [this]
    calc (1 : ℝ) = μ ^ p * (μ ^ p)⁻¹ := (mul_inv_cancel₀ hp.ne').symm
      _ ≤ μ ^ p * M := mul_le_mul_of_nonneg_left hM' hp.le
  calc 1 / (C' * M) * ε ^ p ≤ 1 / C' * μ ^ p * ε ^ p := mul_le_mul_of_nonneg_right key hεp.le
    _ = _ := by ring

theorem section7_dilB_radius (μ ε c' : ℝ) (hμ : 0 < μ) :
    μ * (c' / Real.sqrt μ * Real.sqrt ε) = c' * Real.sqrt (μ * ε) := by
  have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
  have hs : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  have : μ * (c' / Real.sqrt μ * Real.sqrt ε) =
      (Real.sqrt μ * Real.sqrt μ) * (c' / Real.sqrt μ * Real.sqrt ε) := by rw [hsq]
  rw [this, Real.sqrt_mul hμ.le]
  field_simp

end PaperFormalization.Internal

end
