module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Scale
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

/-! # Theorem 1.1, critical case: real arithmetic

`α = 1` at `μγ = 1`; `log(R/ρ) ≥ 1` on `(0, R/4)`; the clamped critical profile
`ρ ↦ max 0 (C ρ (1 + κ log(R/ρ)))` is monotone on `(0, R/4)`; the two-part sphere bound
is below the profile; the near-centre arithmetic after the first Section 3 estimate; near/far assembly. -/

set_option autoImplicit false

public section

open Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- At `μγ = 1` the exponent `α` of Theorem 1.1 equals `1`. -/
theorem section5_crit_alpha_eq_one {nr μγ : ℝ} (hn : 2 ≤ nr) (hμγ : μγ = 1) :
    (-(nr - 1) + Real.sqrt ((nr - 1) ^ 2 + 4 * (nr - 2 + 2 / μγ))) / 2 = 1 := by
  have e : (nr - 1) ^ 2 + 4 * (nr - 2 + 2 / μγ) = (nr + 1) ^ 2 := by rw [hμγ]; ring
  rw [e, Real.sqrt_sq (by linarith)]
  ring

/-- `log(R/ρ) ≥ 1` for `0 < ρ < R/4` (`e < 4`). -/
theorem section5_crit_one_le_log {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R / 4) :
    1 ≤ Real.log (R / ρ) := by
  have h4 : 4 < R / ρ := by rw [lt_div_iff₀ hρ]; linarith
  have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (R / ρ) := Real.log_le_log (Real.exp_pos 1) (by linarith)

/-- The clamped critical profile is monotone on `(0, R/4)`. -/
theorem section5_crit_profile_mono {R C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) :
    MonotoneOn (fun ρ => max 0 (C * ρ * (1 + κ * Real.log (R / ρ)))) (Set.Ioo 0 (R / 4)) := by
  intro ρ₁ h₁ ρ₂ h₂ h12
  refine max_le_max le_rfl ?_
  obtain ⟨h₁0, -⟩ := h₁
  obtain ⟨h₂0, h₂R⟩ := h₂
  have hR : 0 < R := by linarith
  have h1ne : ρ₁ ≠ 0 := h₁0.ne'
  have h2ne : ρ₂ ≠ 0 := h₂0.ne'
  have hL : 1 ≤ Real.log (R / ρ₂) := section5_crit_one_le_log h₂0 h₂R
  have hsplit : Real.log (R / ρ₁) = Real.log (R / ρ₂) + Real.log (ρ₂ / ρ₁) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hlog : Real.log (ρ₂ / ρ₁) ≤ ρ₂ / ρ₁ - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hmul : ρ₁ * Real.log (ρ₂ / ρ₁) ≤ ρ₂ - ρ₁ := by
    have h := mul_le_mul_of_nonneg_left hlog h₁0.le
    have e : ρ₁ * (ρ₂ / ρ₁ - 1) = ρ₂ - ρ₁ := by field_simp
    linarith
  have H1 := mul_le_mul_of_nonneg_left hmul hκ
  have H2 := mul_nonneg hκ (mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 hL))
  have key : ρ₁ * (1 + κ * Real.log (R / ρ₁)) ≤ ρ₂ * (1 + κ * Real.log (R / ρ₂)) := by
    rw [hsplit]
    nlinarith
  calc C * ρ₁ * (1 + κ * Real.log (R / ρ₁)) = C * (ρ₁ * (1 + κ * Real.log (R / ρ₁))) := by ring
    _ ≤ C * (ρ₂ * (1 + κ * Real.log (R / ρ₂))) := mul_le_mul_of_nonneg_left key hC
    _ = C * ρ₂ * (1 + κ * Real.log (R / ρ₂)) := by ring

/-- The two-part sphere bound (v₁: `ρ`, v₂: `κ ρ log((R/2)/ρ)`) is below the critical profile. -/
theorem section5_crit_profile_le {R ρ A₁ A₂ B κ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R / 4)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hB : 0 ≤ B) (hκ : 0 ≤ κ) :
    (A₁ + A₂ * κ) * ρ + B * κ * (ρ * Real.log (R / 2 / ρ)) ≤
      (A₁ + A₂ + B) * ρ * (1 + κ * Real.log (R / ρ)) := by
  have hR : 0 < R := by linarith
  have hL : 1 ≤ Real.log (R / ρ) := section5_crit_one_le_log hρ hρR
  have hL2 : Real.log (R / 2 / ρ) ≤ Real.log (R / ρ) := by
    apply Real.log_le_log (by positivity)
    rw [div_div, div_le_div_iff₀ (by positivity) hρ]
    nlinarith
  have h1 : A₂ * κ * ρ ≤ A₂ * κ * ρ * Real.log (R / ρ) := by
    have h := mul_le_mul_of_nonneg_left hL (mul_nonneg (mul_nonneg hA₂ hκ) hρ.le)
    linarith
  have h2 : B * κ * (ρ * Real.log (R / 2 / ρ)) ≤ B * κ * (ρ * Real.log (R / ρ)) := by
    have := mul_nonneg hB hκ
    have := mul_le_mul_of_nonneg_left hL2 hρ.le
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have h3 : 0 ≤ A₁ * κ * ρ * Real.log (R / ρ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hA₁ hκ) hρ.le) (by linarith)
  have h4 : 0 ≤ B * ρ := mul_nonneg hB hρ.le
  have h5 : 0 ≤ A₂ * ρ := mul_nonneg hA₂ hρ.le
  nlinarith

end PaperFormalization.Internal

end
