module

public import PaperFormalization.Internal.Section8MCBond
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # Section 8 mean control (variable bonding): final arithmetic

From the tested identity, the volume and face estimates, the oscillation bound and the lower bound
of the weighted normalizing integral to the mean control with the explicit constant `s8MCK`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

/-- The constant of the variable mean control (before the factor `1 + Λ`). -/
@[expose] noncomputable def s8MCK (n : ℕ) (R κ₁ κ₂ c₂ M₁ M₂ k₁ k₂ q : ℝ) : ℝ :=
  q⁻¹ * (κ₂ / κ₁ * 2 ^ (n - 1) * (((n - 1 : ℕ) : ℝ) * (M₂ * κ₂ + 10 * c₂ * M₁) + 2 * k₁) +
    (((n - 1 : ℕ) : ℝ) * (15 * c₂ * M₁ * κ₂) + 2 * k₁ * κ₂) * (R / 2) + k₂ + 5 * k₁) * (1 + 1)

/-- Final real arithmetic of the variable mean control. -/
theorem s8MC_final_arith {n : ℕ} {ε r R κ₁ κ₂ c₂ M₁ M₂ k₁ k₂ q L Sr G₀ G₁ vB Λr Φ VOL Err dm
    Δ : ℝ} {β : ℝ≥0} (hβ1 : β < 1) (hε : 0 < ε) (hr : 0 < r) (hrR : r ≤ R / 2)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 ≤ κ₂) (hc₂ : 0 < c₂) (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hq : 0 < q) (hL0 : 0 ≤ L) (hSr0 : 0 ≤ Sr) (hG₀0 : 0 ≤ G₀)
    (hG₁0 : 0 ≤ G₁) (hvB0 : 0 < vB)
    (hdmΦ : |dm| * Φ ≤ |VOL| + |Err|)
    (hVr : |VOL| ≤ ((n - 1 : ℕ) : ℝ) * (M₂ * κ₂ + 10 * c₂ * M₁) / (2 * ε) * Λr +
      ((n - 1 : ℕ) : ℝ) * (15 * c₂ * M₁ * κ₂) * r ^ 2 * Sr * vB)
    (hFr : |Err| ≤ k₁ / ε * Λr + (2 * k₁ * κ₂ * r ^ 2 * Sr +
      (k₂ * (r * |Δ|) + k₁ * ((G₀ + G₁) * (5 * r) ^ (β : ℝ)))) * vB)
    (hΛ : κ₁ * r ^ 2 / (2 * ε) * Λr ≤ κ₂ * r ^ 2 * ((2 : ℝ) ^ (n - 1) * vB) * L)
    (hΦ : q * vB ≤ Φ) :
    |dm| ≤ s8MCK n R κ₁ κ₂ c₂ M₁ M₂ k₁ k₂ q *
      (L + r * |Δ| + r ^ (β : ℝ) * (G₀ + G₁) + r * Sr) := by
  set d : ℝ := ((n - 1 : ℕ) : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set A₃ : ℝ := κ₂ / κ₁ * 2 ^ (n - 1) with hA₃
  have hA₃0 : 0 ≤ A₃ := by rw [hA₃]; positivity
  have hεne : ε ≠ 0 := hε.ne'
  have hκ₁ne : κ₁ ≠ 0 := hκ₁.ne'
  have hcoef : 0 < κ₁ * r ^ 2 / (2 * ε) := by positivity
  have hΛ' : Λr ≤ 2 * ε * A₃ * vB * L := by
    have h1 : κ₁ * r ^ 2 / (2 * ε) * Λr ≤ κ₁ * r ^ 2 / (2 * ε) * (2 * ε * A₃ * vB * L) := by
      calc _ ≤ κ₂ * r ^ 2 * ((2 : ℝ) ^ (n - 1) * vB) * L := hΛ
        _ = κ₁ * r ^ 2 / (2 * ε) * (2 * ε * A₃ * vB * L) := by
          rw [hA₃]
          field_simp
          try ring
    exact le_of_mul_le_mul_left h1 hcoef
  have hr2 : r ^ 2 ≤ R / 2 * r := by nlinarith
  have hR0 : 0 ≤ R := by linarith
  have e5 : d * (M₂ * κ₂ + 10 * c₂ * M₁) / (2 * ε) * Λr ≤
      d * (M₂ * κ₂ + 10 * c₂ * M₁) * A₃ * vB * L := by
    calc _ ≤ d * (M₂ * κ₂ + 10 * c₂ * M₁) / (2 * ε) * (2 * ε * A₃ * vB * L) :=
          mul_le_mul_of_nonneg_left hΛ' (by positivity)
      _ = d * (M₂ * κ₂ + 10 * c₂ * M₁) * A₃ * vB * L := by
          field_simp
          try ring
  have e6 : d * (15 * c₂ * M₁ * κ₂) * r ^ 2 * Sr * vB ≤
      d * (15 * c₂ * M₁ * κ₂) * (R / 2) * (r * Sr) * vB := by
    calc _ = (d * (15 * c₂ * M₁ * κ₂) * Sr * vB) * r ^ 2 := by ring
      _ ≤ (d * (15 * c₂ * M₁ * κ₂) * Sr * vB) * (R / 2 * r) :=
          mul_le_mul_of_nonneg_left hr2 (by positivity)
      _ = _ := by ring
  have e7 : k₁ / ε * Λr ≤ 2 * k₁ * A₃ * vB * L := by
    calc _ ≤ k₁ / ε * (2 * ε * A₃ * vB * L) :=
          mul_le_mul_of_nonneg_left hΛ' (by positivity)
      _ = 2 * k₁ * A₃ * vB * L := by
          field_simp
          try ring
  have h5β : (5 * r) ^ (β : ℝ) ≤ 5 * r ^ (β : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hr.le]
    gcongr
    calc (5 : ℝ) ^ (β : ℝ) ≤ 5 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hβ1.le)
      _ = 5 := Real.rpow_one 5
  have e8 : 2 * k₁ * κ₂ * r ^ 2 * Sr + (k₂ * (r * |Δ|) +
      k₁ * ((G₀ + G₁) * (5 * r) ^ (β : ℝ))) ≤
      2 * k₁ * κ₂ * (R / 2) * (r * Sr) + k₂ * (r * |Δ|) +
        5 * k₁ * (r ^ (β : ℝ) * (G₀ + G₁)) := by
    have f1 : 2 * k₁ * κ₂ * r ^ 2 * Sr ≤ 2 * k₁ * κ₂ * (R / 2) * (r * Sr) := by
      calc _ = (2 * k₁ * κ₂ * Sr) * r ^ 2 := by ring
        _ ≤ (2 * k₁ * κ₂ * Sr) * (R / 2 * r) :=
            mul_le_mul_of_nonneg_left hr2 (by positivity)
        _ = _ := by ring
    have f3 : k₁ * ((G₀ + G₁) * (5 * r) ^ (β : ℝ)) ≤
        5 * k₁ * (r ^ (β : ℝ) * (G₀ + G₁)) := by
      calc _ = (k₁ * (G₀ + G₁)) * (5 * r) ^ (β : ℝ) := by ring
        _ ≤ (k₁ * (G₀ + G₁)) * (5 * r ^ (β : ℝ)) :=
            mul_le_mul_of_nonneg_left h5β (by positivity)
        _ = _ := by ring
    linarith [f1, f3]
  have hmain : |dm| * Φ ≤ vB * (1 * (0 * L + 0 * (r * Sr)) +
      A₃ * (d * (M₂ * κ₂ + 10 * c₂ * M₁) + 2 * k₁) * L +
      (d * (15 * c₂ * M₁ * κ₂) + 2 * k₁ * κ₂) * (R / 2) * (r * Sr) + k₂ * (r * |Δ|) +
      5 * k₁ * (r ^ (β : ℝ) * (G₀ + G₁))) := by
    have hV := hVr.trans (add_le_add e5 e6)
    have hE := hFr.trans (add_le_add e7 (mul_le_mul_of_nonneg_right e8 hvB0.le))
    calc |dm| * Φ ≤ |VOL| + |Err| := hdmΦ
      _ ≤ (d * (M₂ * κ₂ + 10 * c₂ * M₁) * A₃ * vB * L +
            d * (15 * c₂ * M₁ * κ₂) * (R / 2) * (r * Sr) * vB) +
          (2 * k₁ * A₃ * vB * L + (2 * k₁ * κ₂ * (R / 2) * (r * Sr) + k₂ * (r * |Δ|) +
            5 * k₁ * (r ^ (β : ℝ) * (G₀ + G₁))) * vB) := add_le_add hV hE
      _ = _ := by ring
  have hcore := section3MC_core_arith (q := q) (γ := 1) (a₁ := 0) (a₂ := 0)
    (a₃ := A₃ * (d * (M₂ * κ₂ + 10 * c₂ * M₁) + 2 * k₁))
    (a₄ := (d * (15 * c₂ * M₁ * κ₂) + 2 * k₁ * κ₂) * (R / 2)) (a₅ := k₂) (a₆ := 5 * k₁)
    (L := L) (rS := r * Sr) (J := r * |Δ|) (Gβ := r ^ (β : ℝ) * (G₀ + G₁)) (dm := dm)
    one_pos hvB0 hq hΦ le_rfl le_rfl (by positivity) (by positivity) hk₂ (by positivity) hL0
    (by positivity) (by positivity) (by positivity) hmain
  refine hcore.trans (le_of_eq ?_)
  simp only [s8MCK, hA₃, hd]
  ring

/-- The final step of the variable mean control in `ℝ≥0∞` (all analytic inputs as hypotheses). -/
theorem s8MC_mp_finite {n : ℕ} {β : ℝ≥0} (hβ1 : β < 1)
    {Λ ε r R κ₁ κ₂ c₂ M₁ M₂ k₁ k₂ q m cΓ g00 g10 VOL Sm Φ vB : ℝ}
    {LE SE G0E G1E ΛE : ℝ≥0∞} (hΛ0 : 0 < Λ) (hε : 0 < ε) (hr : 0 < r) (hrR : r ≤ R / 2)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 ≤ κ₂) (hc₂ : 0 < c₂) (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hq : 0 < q) (hvB0 : 0 < vB)
    (hLne : LE ≠ ⊤) (hSne : SE ≠ ⊤) (hG0ne : G0E ≠ ⊤) (hG1ne : G1E ≠ ⊤) (hΛne : ΛE ≠ ⊤)
    (hid : VOL + Sm = 0) (hΦ0 : 0 ≤ Φ)
    (hVb : ENNReal.ofReal |VOL| ≤
      ENNReal.ofReal (((n - 1 : ℕ) : ℝ) * (M₂ * κ₂ + 10 * c₂ * M₁) / (2 * ε)) * ΛE +
      ENNReal.ofReal (((n - 1 : ℕ) : ℝ) * (15 * c₂ * M₁ * κ₂) * r ^ 2 * SE.toReal * vB))
    (hFb : ENNReal.ofReal |Sm - (m - cΓ) * Φ| ≤
      ENNReal.ofReal (k₁ / ε) * ΛE +
      ENNReal.ofReal ((2 * k₁ * κ₂ * r ^ 2 * SE.toReal +
        (k₂ * (r * |g00 - g10|) + k₁ * ((G0E.toReal + G1E.toReal) * (5 * r) ^ (β : ℝ)))) * vB))
    (hΛ : κ₁ * r ^ 2 / (2 * ε) * ΛE.toReal ≤ κ₂ * r ^ 2 * ((2 : ℝ) ^ (n - 1) * vB) * LE.toReal)
    (hΦ : q * vB ≤ Φ) :
    ENNReal.ofReal |m - cΓ| ≤
      ENNReal.ofReal (s8MCK n R κ₁ κ₂ c₂ M₁ M₂ k₁ k₂ q * (1 + Λ)) *
        (LE + ENNReal.ofReal (r * |g00 - g10|) + ENNReal.ofReal (r ^ (β : ℝ)) * (G0E + G1E) +
          ENNReal.ofReal r * SE) := by
  rw [← ENNReal.ofReal_toReal hΛne] at hVb hFb
  have hVr := section3MC_real_of_ennreal (by positivity) ENNReal.toReal_nonneg
    (by positivity) hVb
  have hFr := section3MC_real_of_ennreal (by positivity) ENNReal.toReal_nonneg
    (by positivity) hFb
  have hsum : (m - cΓ) * Φ = -VOL - (Sm - (m - cΓ) * Φ) := by linarith [hid]
  have hdmΦ : |m - cΓ| * Φ ≤ |VOL| + |Sm - (m - cΓ) * Φ| := by
    calc |m - cΓ| * Φ = |(m - cΓ) * Φ| := by rw [abs_mul, abs_of_nonneg hΦ0]
      _ = |-VOL - (Sm - (m - cΓ) * Φ)| := by rw [← hsum]
      _ ≤ |-VOL| + |Sm - (m - cΓ) * Φ| := abs_sub _ _
      _ = _ := by rw [abs_neg]
  have hcore := s8MC_final_arith (n := n) (β := β) (Δ := g00 - g10) hβ1 hε hr hrR hκ₁ hκ₂ hc₂
    hM₁0 hM₂0 hk₁ hk₂ hq ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg hvB0 hdmΦ hVr hFr hΛ hΦ
  have hK0 : 0 ≤ s8MCK n R κ₁ κ₂ c₂ M₁ M₂ k₁ k₂ q := by
    unfold s8MCK
    have : 0 ≤ R := by linarith
    positivity
  have hZ0 : 0 ≤ LE.toReal + r * |g00 - g10| + r ^ (β : ℝ) * (G0E.toReal + G1E.toReal) +
      r * SE.toReal := by positivity
  have hcore' : |m - cΓ| ≤ s8MCK n R κ₁ κ₂ c₂ M₁ M₂ k₁ k₂ q * (1 + Λ) *
      (LE.toReal + r * |g00 - g10| + r ^ (β : ℝ) * (G0E.toReal + G1E.toReal) +
        r * SE.toReal) := by
    have := mul_nonneg (mul_nonneg hK0 hΛ0.le) hZ0
    nlinarith
  exact section3MC_ennreal_conclude hr (mul_nonneg hK0 (by linarith)) ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal hLne).symm (ENNReal.ofReal_toReal hSne).symm
    (ENNReal.ofReal_toReal hG0ne).symm (ENNReal.ofReal_toReal hG1ne).symm hcore'

end PaperFormalization.Internal

end
