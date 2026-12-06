module

public import PaperFormalization.Internal.Section7MainStatementsHelpers
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-! # Theorem 1.2, setup step: arithmetic

`h(s) = 1 − √(1 − s²)` satisfies `0 ≤ h ≤ s²` and `|2h − s²| ≤ s⁴` on `[0, 1]`; the pointwise (FG_bound_2)
estimate from the Lemma 5.6 package bounds, the vertical bound `|d| ≤ δ/(2ε) C_v K` and the gradient bound
`|p| ≤ Λ K_g K (ε + r²)^{-1/2}`. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

theorem section7_setup7_hgr_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ t7hgr s ∧ t7hgr s ≤ s ^ 2 ∧ |2 * t7hgr s - s ^ 2| ≤ s ^ 4 := by
  have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hu0 : 0 ≤ Real.sqrt (1 - s ^ 2) := Real.sqrt_nonneg _
  have hu2 : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1
  have hu1 : Real.sqrt (1 - s ^ 2) ≤ 1 := by nlinarith
  have hus : 1 - Real.sqrt (1 - s ^ 2) ≤ s ^ 2 := by nlinarith
  have he : 2 * (1 - Real.sqrt (1 - s ^ 2)) - s ^ 2 = (1 - Real.sqrt (1 - s ^ 2)) ^ 2 := by
    linear_combination (-1 : ℝ) * hu2
  have hsq : (1 - Real.sqrt (1 - s ^ 2)) ^ 2 ≤ s ^ 4 := by
    calc (1 - Real.sqrt (1 - s ^ 2)) ^ 2 ≤ (s ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hus 2
      _ = s ^ 4 := by ring
  refine ⟨show 0 ≤ 1 - Real.sqrt (1 - s ^ 2) by linarith, hus, ?_⟩
  show |2 * (1 - Real.sqrt (1 - s ^ 2)) - s ^ 2| ≤ s ^ 4
  rw [he, abs_of_nonneg (sq_nonneg _)]
  exact hsq

theorem section7_setup7_rq {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    r * (ε + r ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
  have hp : 0 < ε + r ^ 2 := by positivity
  rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, div_le_one (Real.sqrt_pos.2 hp)]
  calc r = |r| := (abs_of_nonneg hr).symm
    _ ≤ Real.sqrt (ε + r ^ 2) := Real.abs_le_sqrt (by linarith)

theorem section7_setup7_C_pos {K Kg Cv Λ : ℝ} (hK : 0 ≤ K) (hKg : 1 ≤ Kg) (hCv : 0 < Cv)
    (hΛ : 0 ≤ Λ) :
    0 < 1 + K + K * (Cv * K + Λ * Kg * K + Kg * K + 1) ∧
      K ≤ 1 + K + K * (Cv * K + Λ * Kg * K + Kg * K + 1) := by
  have h1 : 0 ≤ Cv * K + Λ * Kg * K + Kg * K + 1 := by
    have := mul_nonneg hCv.le hK
    have := mul_nonneg (mul_nonneg hΛ (by linarith : (0 : ℝ) ≤ Kg)) hK
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ Kg) hK
    linarith
  have h2 := mul_nonneg hK h1
  constructor <;> linarith

theorem section7_setup7_real_of_ofReal_G {x C ε Bd a b : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hBd : 0 ≤ Bd) (ha : 0 ≤ a) (hb : 0 ≤ b) (E : ℝ≥0∞) (hE : E ≤ ENNReal.ofReal Bd)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal C *
      (ENNReal.ofReal ε * E + ENNReal.ofReal a + ENNReal.ofReal b)) :
    x ≤ C * (ε * Bd + a + b) := by
  have h2 : ENNReal.ofReal x ≤ ENNReal.ofReal C *
      (ENNReal.ofReal ε * ENNReal.ofReal Bd + ENNReal.ofReal a + ENNReal.ofReal b) :=
    h.trans (by gcongr)
  rw [← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_add (by positivity) ha,
    ← ENNReal.ofReal_add (by positivity) hb, ← ENNReal.ofReal_mul hC] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

/-- The pointwise (FG_bound_2) estimate at one base point `t` (`r = ‖t‖`, `η = h(r)`, `q = (ε+r²)^{-1/2}`). -/
theorem section7_setup7_pointwise {ε r η q K Kg Cv Λ β Fn avgd nDb e g1 g2 sg vb : ℝ}
    (hε : 0 < ε) (hr : 0 ≤ r) (hK : 0 ≤ K) (hKg : 1 ≤ Kg) (hCv : 0 < Cv) (hΛ : 0 ≤ Λ)
    (hη : η ≤ r ^ 2) (he : |e| ≤ r ^ 4) (hrq : r * q ≤ 1)
    (havg : avgd ≤ (ε + 2 * η) / (2 * ε) * (Cv * K))
    (hnDb0 : 0 ≤ nDb) (hnDb : nDb ≤ Λ * (Kg * K * q))
    (hFn : Fn ≤ K * (ε * r * avgd + |e| * nDb))
    (hvb : |vb| ≤ Kg * K)
    (hG1 : |g1| ≤ K * (ε * ((ε + 2 * η) / (2 * ε) * (Cv * K)) + r ^ 2 * |vb| + r ^ 2))
    (hG2 : |g2 + sg| ≤ K * r ^ (1 + β)) :
    Fn ≤ (1 + K + K * (Cv * K + Λ * Kg * K + Kg * K + 1)) * r * (ε + r ^ 2) ∧
    |g1 + g2 + sg| ≤ (1 + K + K * (Cv * K + Λ * Kg * K + Kg * K + 1)) * (ε + r ^ 2) +
      (1 + K + K * (Cv * K + Λ * Kg * K + Kg * K + 1)) * r ^ (1 + β) := by
  have hεe : ε * ((ε + 2 * η) / (2 * ε) * (Cv * K)) = (ε + 2 * η) / 2 * (Cv * K) := by
    have h2 : ε * ((ε + 2 * η) / (2 * ε)) = (ε + 2 * η) / 2 := by
      rw [mul_div_assoc', mul_comm 2 ε, mul_div_mul_left _ _ hε.ne']
    rw [← mul_assoc, h2]
  have hhalf : (ε + 2 * η) / 2 ≤ ε + r ^ 2 := by linarith
  have hCvK : 0 ≤ Cv * K := mul_nonneg hCv.le hK
  have hKgK : 0 ≤ Kg * K := mul_nonneg (by linarith) hK
  have hpos : 0 ≤ ε + r ^ 2 := by positivity
  have hrε : 0 ≤ r * (ε + r ^ 2) := mul_nonneg hr hpos
  have hF1 : ε * r * avgd ≤ Cv * K * (r * (ε + r ^ 2)) := by
    calc ε * r * avgd ≤ ε * r * ((ε + 2 * η) / (2 * ε) * (Cv * K)) :=
          mul_le_mul_of_nonneg_left havg (by positivity)
      _ = r * ((ε + 2 * η) / 2 * (Cv * K)) := by rw [← hεe]; ring
      _ ≤ r * ((ε + r ^ 2) * (Cv * K)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhalf hCvK) hr
      _ = Cv * K * (r * (ε + r ^ 2)) := by ring
  have hr3 : r ^ 4 * q ≤ r * (ε + r ^ 2) := by
    have h4 : r ^ 4 * q = r ^ 3 * (r * q) := by ring
    rw [h4]
    calc r ^ 3 * (r * q) ≤ r ^ 3 * 1 := mul_le_mul_of_nonneg_left hrq (by positivity)
      _ ≤ r * (ε + r ^ 2) := by nlinarith [mul_nonneg hr hε.le]
  have hF2 : |e| * nDb ≤ Λ * Kg * K * (r * (ε + r ^ 2)) := by
    calc |e| * nDb ≤ r ^ 4 * (Λ * (Kg * K * q)) := mul_le_mul he hnDb hnDb0 (by positivity)
      _ = Λ * Kg * K * (r ^ 4 * q) := by ring
      _ ≤ Λ * Kg * K * (r * (ε + r ^ 2)) :=
          mul_le_mul_of_nonneg_left hr3 (mul_nonneg (mul_nonneg hΛ (by linarith)) hK)
  have hC1 : K * (Cv * K + Λ * Kg * K) ≤ 1 + K + K * (Cv * K + Λ * Kg * K + Kg * K + 1) := by
    nlinarith [mul_nonneg hK hKgK]
  constructor
  · calc Fn ≤ K * (ε * r * avgd + |e| * nDb) := hFn
      _ ≤ K * (Cv * K * (r * (ε + r ^ 2)) + Λ * Kg * K * (r * (ε + r ^ 2))) :=
          mul_le_mul_of_nonneg_left (add_le_add hF1 hF2) hK
      _ = K * (Cv * K + Λ * Kg * K) * (r * (ε + r ^ 2)) := by ring
      _ ≤ (1 + K + K * (Cv * K + Λ * Kg * K + Kg * K + 1)) * (r * (ε + r ^ 2)) :=
          mul_le_mul_of_nonneg_right hC1 hrε
      _ = _ := by ring
  · have hg1 : |g1| ≤ K * (Cv * K + Kg * K + 1) * (ε + r ^ 2) := by
      have h1 : r ^ 2 ≤ ε + r ^ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right hhalf hCvK
      have h3 : r ^ 2 * |vb| ≤ (ε + r ^ 2) * (Kg * K) := mul_le_mul h1 hvb (abs_nonneg _) hpos
      calc |g1| ≤ K * (ε * ((ε + 2 * η) / (2 * ε) * (Cv * K)) + r ^ 2 * |vb| + r ^ 2) := hG1
        _ = K * ((ε + 2 * η) / 2 * (Cv * K) + r ^ 2 * |vb| + r ^ 2) := by rw [hεe]
        _ ≤ K * ((ε + r ^ 2) * (Cv * K) + (ε + r ^ 2) * (Kg * K) + (ε + r ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hK
        _ = K * (Cv * K + Kg * K + 1) * (ε + r ^ 2) := by ring
    have hC2 : K * (Cv * K + Kg * K + 1) ≤ 1 + K + K * (Cv * K + Λ * Kg * K + Kg * K + 1) := by
      nlinarith [mul_nonneg hK (mul_nonneg (mul_nonneg hΛ (by linarith : (0 : ℝ) ≤ Kg)) hK)]
    have hKC := (section7_setup7_C_pos hK hKg hCv hΛ).2
    have hrb : 0 ≤ r ^ (1 + β) := Real.rpow_nonneg hr _
    calc |g1 + g2 + sg| = |g1 + (g2 + sg)| := by rw [add_assoc]
      _ ≤ |g1| + |g2 + sg| := abs_add_le _ _
      _ ≤ K * (Cv * K + Kg * K + 1) * (ε + r ^ 2) + K * r ^ (1 + β) := add_le_add hg1 hG2
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hC2 hpos)
          (mul_le_mul_of_nonneg_right hKC hrb)

end PaperFormalization.Internal

end
