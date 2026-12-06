module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Separated estimate, variable `γ`, auxiliaries: flux bounds and constants

Variable-`γ` analogues of the `γ`-dependent real lemmas of `Section2SepRegularityAux`. The conormal flux is
`q = -γᵢ(x)⁻¹ (v₊ - v₋)` with `γ₀ ≤ γᵢ` and `|γᵢ(x) - γᵢ(y)| ≤ Λ' |x - y|` (`Λ' = max Λ 0`); the product rule
`[γ⁻¹ w]_β ≤ γ₀⁻¹ [w]_β + (Λ'/γ₀²) diam^{1-β} ‖w‖∞` gives the extra term `h (A + Φ)` with
`h ≥ Λ' γ₀⁻² (2ρ)^{1-β}`. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- Pointwise bound of the variable conormal flux `-g⁻¹ (a - b)` for `γ₀ ≤ g`. -/
theorem section8_sepv_q_abs {g a b A Φ γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hg : γ₀ ≤ g) (ha : |a| ≤ A)
    (hb : |b| ≤ Φ) : |-g⁻¹ * (a - b)| ≤ γ₀⁻¹ * (A + Φ) := by
  have hgp : 0 < g := hγ₀.trans_le hg
  have hgi : 0 < g⁻¹ := inv_pos.2 hgp
  have hgg : g⁻¹ ≤ γ₀⁻¹ := inv_anti₀ hγ₀ hg
  have hab : |a - b| ≤ A + Φ := (abs_sub a b).trans (add_le_add ha hb)
  have hA : 0 ≤ A + Φ := (abs_nonneg _).trans hab
  rw [abs_mul, abs_neg, abs_of_pos hgi]
  calc g⁻¹ * |a - b| ≤ g⁻¹ * (A + Φ) := mul_le_mul_of_nonneg_left hab hgi.le
    _ ≤ γ₀⁻¹ * (A + Φ) := mul_le_mul_of_nonneg_right hgg hA

/-- Hölder quotient bound of the variable conormal flux. `e` is the distance of the two points, `t = e ^ β`,
and `e ≤ Lp * t`. -/
theorem section8_sepv_q_holder {g₁ g₂ a b c d γ₀ Λ' e t Lp A B₀ Φ : ℝ} (hγ₀ : 0 < γ₀)
    (h1 : γ₀ ≤ g₁) (h2 : γ₀ ≤ g₂) (hΛ0 : 0 ≤ Λ') (hΛ : |g₁ - g₂| ≤ Λ' * e) (he : 0 ≤ e)
    (het : e ≤ Lp * t) (hac : |a - c| ≤ A * t) (hbd : |b - d| ≤ B₀ * t) (hcd : |c - d| ≤ A + Φ) :
    |-g₁⁻¹ * (a - b) - -g₂⁻¹ * (c - d)| ≤
      (γ₀⁻¹ * (A + B₀) + Λ' * γ₀⁻¹ ^ 2 * Lp * (A + Φ)) * t := by
  have hg1 : 0 < g₁ := hγ₀.trans_le h1
  have hg2 : 0 < g₂ := hγ₀.trans_le h2
  have hi1 : 0 < g₁⁻¹ := inv_pos.2 hg1
  have hi2 : 0 < g₂⁻¹ := inv_pos.2 hg2
  have hc1 : g₁⁻¹ ≤ γ₀⁻¹ := inv_anti₀ hγ₀ h1
  have hc2 : g₂⁻¹ ≤ γ₀⁻¹ := inv_anti₀ hγ₀ h2
  have hA : 0 ≤ A + Φ := (abs_nonneg _).trans hcd
  have hγi : 0 < γ₀⁻¹ := inv_pos.2 hγ₀
  have hdiff : |g₁⁻¹ - g₂⁻¹| ≤ γ₀⁻¹ ^ 2 * (Λ' * e) := by
    have e1 : g₁⁻¹ - g₂⁻¹ = g₁⁻¹ * g₂⁻¹ * (g₂ - g₁) := by field_simp
    rw [e1, abs_mul, abs_of_pos (mul_pos hi1 hi2), abs_sub_comm]
    calc g₁⁻¹ * g₂⁻¹ * |g₁ - g₂| ≤ γ₀⁻¹ * γ₀⁻¹ * (Λ' * e) :=
          mul_le_mul (mul_le_mul hc1 hc2 hi2.le hγi.le) hΛ (abs_nonneg _) (by positivity)
      _ = γ₀⁻¹ ^ 2 * (Λ' * e) := by ring
  have hsplit : -g₁⁻¹ * (a - b) - -g₂⁻¹ * (c - d) =
      -g₁⁻¹ * ((a - c) - (b - d)) - (g₁⁻¹ - g₂⁻¹) * (c - d) := by ring
  have hAB : |(a - c) - (b - d)| ≤ (A + B₀) * t := by
    calc |(a - c) - (b - d)| ≤ |a - c| + |b - d| := abs_sub _ _
      _ ≤ A * t + B₀ * t := add_le_add hac hbd
      _ = (A + B₀) * t := by ring
  have hA0 : 0 ≤ (A + B₀) * t := (abs_nonneg _).trans hAB
  have hfirst : |-g₁⁻¹ * ((a - c) - (b - d))| ≤ γ₀⁻¹ * ((A + B₀) * t) := by
    rw [abs_mul, abs_neg, abs_of_pos hi1]
    exact (mul_le_mul_of_nonneg_left hAB hi1.le).trans (mul_le_mul_of_nonneg_right hc1 hA0)
  have hsecond : |(g₁⁻¹ - g₂⁻¹) * (c - d)| ≤ Λ' * γ₀⁻¹ ^ 2 * Lp * (A + Φ) * t := by
    rw [abs_mul]
    have h3 : γ₀⁻¹ ^ 2 * (Λ' * e) ≤ γ₀⁻¹ ^ 2 * (Λ' * (Lp * t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left het hΛ0) (by positivity)
    calc |g₁⁻¹ - g₂⁻¹| * |c - d| ≤ (γ₀⁻¹ ^ 2 * (Λ' * (Lp * t))) * (A + Φ) :=
          mul_le_mul (hdiff.trans h3) hcd (abs_nonneg _) (by
            have : 0 ≤ γ₀⁻¹ ^ 2 * (Λ' * e) := by positivity
            exact this.trans h3)
      _ = Λ' * γ₀⁻¹ ^ 2 * Lp * (A + Φ) * t := by ring
  rw [hsplit]
  calc _ ≤ |-g₁⁻¹ * ((a - c) - (b - d))| + |(g₁⁻¹ - g₂⁻¹) * (c - d)| := abs_sub _ _
    _ ≤ γ₀⁻¹ * ((A + B₀) * t) + Λ' * γ₀⁻¹ ^ 2 * Lp * (A + Φ) * t := add_le_add hfirst hsecond
    _ = _ := by ring

/-- `e ≤ L ^ (1 - β) * e ^ β` for `0 ≤ e ≤ L` and `β ≤ 1`. -/
theorem section8_sepv_dist_le {e L β : ℝ} (he : 0 ≤ e) (heL : e ≤ L) (hβ1 : β ≤ 1) :
    e ≤ L ^ (1 - β) * e ^ β := by
  rcases he.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (Real.rpow_nonneg (he.trans heL) _) (Real.rpow_nonneg le_rfl _)
  · have h1 : e = e ^ (1 - β) * e ^ β := by
      rw [← Real.rpow_add hpos]; simp
    have h2 : e ^ (1 - β) ≤ L ^ (1 - β) := Real.rpow_le_rpow he heL (by linarith)
    calc e = e ^ (1 - β) * e ^ β := h1
      _ ≤ L ^ (1 - β) * e ^ β := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg he _)

/-- The constant of a variable boundary patch: `C_V (Φ + N)` with `N` from the flux data. -/
theorem section8_sepv_near_const {CV C₀ CT g h κ Φ K : ℝ} (hCV : 0 ≤ CV) (hC₀ : 0 ≤ C₀)
    (hCT : 0 ≤ CT) (hg : 0 ≤ g) (hh : 0 ≤ h) (hκ : 0 < κ) (hΦ : 0 ≤ Φ)
    (hK : CV * (1 + g * (2 * C₀ + 1 + CT) + h * (C₀ + 1)) ≤ K) :
    CV * (Φ + (g * (C₀ * Φ + Φ) + (g * (C₀ * Φ + CT / κ * Φ) + h * (C₀ * Φ + Φ)))) ≤
      K * (1 + 1 / κ) * Φ := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / κ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hCTk : CT / κ = CT * t := by rw [ht]; ring
  rw [← ht]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 1 + g * (2 * C₀ + 1 + CT) + h * (C₀ + 1) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hY : 1 + g * (2 * C₀ + 1) + g * CT * t + h * (C₀ + 1) ≤ X * (1 + t) := by
    have e : X * (1 + t) - (1 + g * (2 * C₀ + 1) + g * CT * t + h * (C₀ + 1)) =
        g * CT + t * (1 + g * (2 * C₀ + 1) + h * (C₀ + 1)) := by rw [hX]; ring
    have : 0 ≤ g * CT + t * (1 + g * (2 * C₀ + 1) + h * (C₀ + 1)) := by positivity
    linarith
  have eL : CV * (Φ + (g * (C₀ * Φ + Φ) + (g * (C₀ * Φ + CT * t * Φ) + h * (C₀ * Φ + Φ)))) =
      CV * Φ * (1 + g * (2 * C₀ + 1) + g * CT * t + h * (C₀ + 1)) := by ring
  rw [hCTk, eL]
  rw [← hX] at hK
  calc CV * Φ * (1 + g * (2 * C₀ + 1) + g * CT * t + h * (C₀ + 1)) ≤ CV * Φ * (X * (1 + t)) :=
        mul_le_mul_of_nonneg_left hY (mul_nonneg hCV hΦ)
    _ = CV * X * (1 + t) * Φ := by ring
    _ ≤ K * (1 + t) * Φ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by linarith)) hΦ

/-- `D = B + c` gives the rotation-form placement of the Section 2 inclusion Hölder estimate with the identity rotation. -/
theorem section8_sepv_placement_refl {n : ℕ} {B D : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} (h : D = (fun x => x + c) '' B) :
    D = (fun x => LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) x + c) '' B := by
  rw [h]
  rfl

end PaperFormalization.Internal

end
