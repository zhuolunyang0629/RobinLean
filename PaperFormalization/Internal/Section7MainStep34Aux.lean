module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # STEP34-S auxiliary real-analysis lemmas (Section7MainStep34Aux)

Pure real-variable inequalities used by `section7_t7_step34_super`: the constant-Hölder smallness lemma,
the lower bound `κ/2 · r₀^{1-α} ≤ C₁` from Step 3, and the Step-4 evaluation. -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- `b r^m ≤ a` for `0 ≤ r ≤ (a/b)^{1/m}`. -/
theorem section7_step34_pow_le {a b m r : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hr0 : 0 ≤ r) (hr : r ≤ (a / b) ^ m⁻¹) : b * r ^ m ≤ a := by
  have h1 : r ^ m ≤ ((a / b) ^ m⁻¹) ^ m := Real.rpow_le_rpow hr0 hr hm.le
  rw [Real.rpow_inv_rpow (by positivity) hm.ne'] at h1
  calc b * r ^ m ≤ b * (a / b) := by gcongr
    _ = a := by field_simp

/-- `C₂ r^{1+m} = (C₂ r^m) r`. -/
theorem section7_step34_pow_succ {C₂ m r : ℝ} (hr : 0 < r) :
    C₂ * r ^ (1 + m) = (C₂ * r ^ m) * r := by
  rw [Real.rpow_add hr, Real.rpow_one]; ring

/-- Step 3: from `V(r₀) ≥ κ r₀`, `|V − C₁ h| ≤ C₂ r₀^{1+m}`, `r₀ ≤ h(r₀) ≤ r₀^α`, `C₂ r₀^m ≤ κ/2`,
get `κ/2 · r₀^{1-α} ≤ C₁`. -/
theorem section7_step34_C1_lower {α m κ C₂ C₁ r₀ hr₀ V : ℝ} (hr : 0 < r₀) (hκ : 0 < κ)
    (hlo : r₀ ≤ hr₀) (hup : hr₀ ≤ r₀ ^ α)
    (hC : |V - C₁ * hr₀| ≤ C₂ * r₀ ^ (1 + m)) (hV : κ * r₀ ≤ V)
    (hsmall : C₂ * r₀ ^ m ≤ κ / 2) : κ / 2 * r₀ ^ (1 - α) ≤ C₁ := by
  have hpow : C₂ * r₀ ^ (1 + m) ≤ κ / 2 * r₀ := by
    rw [section7_step34_pow_succ hr]; exact mul_le_mul_of_nonneg_right hsmall hr.le
  have h1 : κ / 2 * r₀ ≤ C₁ * hr₀ := by
    have := (abs_le.1 hC).2
    linarith
  have hh : 0 < hr₀ := lt_of_lt_of_le hr hlo
  have hC1 : 0 < C₁ := by
    by_contra hneg
    replace hneg := not_lt.1 hneg
    have : C₁ * hr₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hh.le
    have : 0 < κ / 2 * r₀ := by positivity
    linarith
  have h2 : C₁ * hr₀ ≤ C₁ * r₀ ^ α := mul_le_mul_of_nonneg_left hup hC1.le
  have hα : 0 < r₀ ^ α := Real.rpow_pos_of_pos hr α
  have h3 : r₀ ^ (1 - α) * r₀ ^ α = r₀ := by
    rw [← Real.rpow_add hr]; simp
  refine le_of_mul_le_mul_right ?_ hα
  calc κ / 2 * r₀ ^ (1 - α) * r₀ ^ α = κ / 2 * r₀ := by rw [mul_assoc, h3]
    _ ≤ C₁ * r₀ ^ α := h1.trans h2

/-- Step 4 evaluation: `0 ≤ c ≤ C₁`, `r ≤ h`, `C₂ r^m ≤ c/2` give `c/2 · h ≤ V`. -/
theorem section7_step34_value {m c C₂ C₁ r h V : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc : c ≤ C₁) (hrh : r ≤ h)
    (hsmall : C₂ * r ^ m ≤ c / 2) (hC : |V - C₁ * h| ≤ C₂ * r ^ (1 + m)) :
    c / 2 * h ≤ V := by
  have hh : 0 ≤ h := hr.le.trans hrh
  have e1 : C₂ * r ^ (1 + m) ≤ c / 2 * h := by
    rw [section7_step34_pow_succ hr]
    calc C₂ * r ^ m * r ≤ c / 2 * r := mul_le_mul_of_nonneg_right hsmall hr.le
      _ ≤ c / 2 * h := by
        have : 0 ≤ c / 2 := by linarith
        exact mul_le_mul_of_nonneg_left hrh this
  have e2 : c * h ≤ C₁ * h := mul_le_mul_of_nonneg_right hc hh
  have := (abs_le.1 hC).1
  linarith

/-- `(a √ε)^α = a^α ε^{α/2}`. -/
theorem section7_step34_rpow_sqrt {a ε : ℝ} (α : ℝ) (ha : 0 ≤ a) (hε : 0 ≤ ε) :
    (a * Real.sqrt ε) ^ α = a ^ α * ε ^ (α / 2) := by
  rw [Real.mul_rpow ha (Real.sqrt_nonneg ε), Real.sqrt_eq_rpow, ← Real.rpow_mul hε]
  congr 2; ring

end PaperFormalization.Internal

end
