module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import PaperFormalization.Internal.Section5UHReducedPointwise

/-! # Theorems 1.1 / 1.5, weighted reduction step: pointwise bounds at a general exponent `s`

With `q = ε + |t|²` and `q' = ε/μ + |t|²` (so `q ≤ max(μ,1) q'`):
* `section5_stepw_weight_le`: `c r^e q^j / μ / (r^α q'^{1-s}) ≤ c (max(μ,1)/μ) R^x`,
  `x = e + 2j − 2(1−s) − α ≥ 0`, `j ≤ 1 − s`;
* `section5_stepw_fibre_bounds`: from the fibre bounds `|d| ≤ (δ/2ε) K q^{-s}`, `|p| ≤ Λ K q^{-s}`,
  `|v| ≤ K` and the Lemma 5.6 package bounds, `|F| ≲ C₆(K+1)(|t| q^{1-s} + |t|^{2+σ} q^{-s})` and
  `|G̃₁| ≲ C₆(K+1)(q^{1-s} + |t|²)`;
* `section5_stepw_ratio_bounds`: the weighted ratios of `μ⁻¹F` (σ', s) and `μ⁻¹G̃₁` (σ' − 1, s). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace PaperFormalization.Internal

theorem section5_stepw_weight_le (μ ε R r s α e j x c : ℝ) (hμ : 0 < μ) (hε : 0 < ε)
    (hr : 0 < r) (hrR : r ≤ R) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hj : j ≤ 1 - s)
    (hx : x = e + 2 * j - 2 * (1 - s) - α) (hx0 : 0 ≤ x) (hc : 0 ≤ c) :
    c * r ^ e * (ε + r ^ 2) ^ j / μ / (r ^ α * (ε / μ + r ^ 2) ^ (1 - s)) ≤
      c * (max μ 1 / μ) * R ^ x := by
  set N : ℝ := max μ 1 with hN
  have hN1 : 1 ≤ N := le_max_right _ _
  have hNμ : μ ≤ N := le_max_left _ _
  have hN0 : 0 < N := by linarith
  set q : ℝ := ε + r ^ 2 with hq
  set q' : ℝ := ε / μ + r ^ 2 with hq'
  have hr2 : 0 < r ^ 2 := by positivity
  have hq0 : 0 < q := by positivity
  have hq'0 : 0 < q' := by positivity
  have hqq' : q ≤ N * q' := by
    have h1 : ε ≤ N * (ε / μ) := by
      rw [← mul_div_assoc, le_div_iff₀ hμ]
      nlinarith
    have h2 : r ^ 2 ≤ N * r ^ 2 := by nlinarith
    rw [hq, hq', mul_add]
    linarith
  have hpow : q ^ (1 - s) ≤ N * q' ^ (1 - s) := by
    calc q ^ (1 - s) ≤ (N * q') ^ (1 - s) := Real.rpow_le_rpow hq0.le hqq' (by linarith)
      _ = N ^ (1 - s) * q' ^ (1 - s) := Real.mul_rpow hN0.le hq'0.le
      _ ≤ N * q' ^ (1 - s) := by
          have hN' : N ^ (1 - s) ≤ N := by
            calc N ^ (1 - s) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
              _ = N := Real.rpow_one N
          exact mul_le_mul_of_nonneg_right hN' (Real.rpow_nonneg hq'0.le _)
  have hqj : q ^ (j - (1 - s)) ≤ r ^ (2 * j - 2 * (1 - s)) := by
    have h1 : q ^ (j - (1 - s)) ≤ (r ^ 2) ^ (j - (1 - s)) :=
      Real.rpow_le_rpow_of_nonpos hr2 (by rw [hq]; linarith) (by linarith)
    have h2 : (r ^ 2) ^ (j - (1 - s)) = r ^ (2 * j - 2 * (1 - s)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      congr 1
      push_cast
      ring
    linarith
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have hrβ : 0 < r ^ e := Real.rpow_pos_of_pos hr e
  have hqs : 0 < q ^ (1 - s) := Real.rpow_pos_of_pos hq0 _
  have hqj0 : 0 < q ^ j := Real.rpow_pos_of_pos hq0 _
  have hDlow : r ^ α * q ^ (1 - s) / N ≤ r ^ α * q' ^ (1 - s) := by
    rw [div_le_iff₀ hN0]
    calc r ^ α * q ^ (1 - s) ≤ r ^ α * (N * q' ^ (1 - s)) :=
          mul_le_mul_of_nonneg_left hpow hrα.le
      _ = r ^ α * q' ^ (1 - s) * N := by ring
  have hpos : 0 < r ^ α * q ^ (1 - s) / N := by positivity
  have e1 : r ^ (e - α) = r ^ e / r ^ α := Real.rpow_sub hr e α
  have e2 : q ^ (j - (1 - s)) = q ^ j / q ^ (1 - s) := Real.rpow_sub hq0 j (1 - s)
  have e3 : r ^ (e - α) * r ^ (2 * j - 2 * (1 - s)) = r ^ x := by
    rw [← Real.rpow_add hr, hx]
    congr 1
    ring
  calc c * r ^ e * q ^ j / μ / (r ^ α * q' ^ (1 - s))
      ≤ c * r ^ e * q ^ j / μ / (r ^ α * q ^ (1 - s) / N) :=
        div_le_div_of_nonneg_left (by positivity) hpos hDlow
    _ = c * (N / μ) * (r ^ (e - α) * q ^ (j - (1 - s))) := by
        rw [e1, e2]
        field_simp
    _ ≤ c * (N / μ) * (r ^ (e - α) * r ^ (2 * j - 2 * (1 - s))) := by
        gcongr
    _ = c * (N / μ) * r ^ x := by rw [e3]
    _ ≤ c * (N / μ) * R ^ x := by
        gcongr

theorem section5_stepw_fibre_bounds {d : ℕ} (ε σ s K C₆ Aq Cδ Λ : ℝ)
    (t : EuclideanSpace ℝ (Fin d))
    (dd vv : ℝ → ℝ) (pp : ℝ → EuclideanSpace ℝ (Fin d))
    (F0 Db : EuclideanSpace ℝ (Fin d)) (G1 e δ b : ℝ)
    (hε : 0 < ε) (hK : 0 ≤ K) (hC₆ : 0 ≤ C₆) (hAq : 0 ≤ Aq) (hCδ : 0 ≤ Cδ) (hΛ : 0 ≤ Λ)
    (hδ0 : 0 ≤ δ) (hδq : δ ≤ Cδ * (ε + ‖t‖ ^ 2))
    (he : |e| ≤ Aq * ‖t‖ ^ (2 + σ))
    (hdm : AEStronglyMeasurable dd (volume.restrict (Set.Ioo (-ε) ε)))
    (hd : ∀ᵐ z ∂(volume.restrict (Set.Ioo (-ε) ε)),
      |dd z| ≤ (δ / (2 * ε)) * (K * (ε + ‖t‖ ^ 2) ^ (-s)))
    (hp : ∀ᵐ z ∂(volume.restrict (Set.Ioo (-ε) ε)),
      ‖pp z‖ ≤ Λ * (K * (ε + ‖t‖ ^ 2) ^ (-s)))
    (hv : ∀ᵐ z ∂(volume.restrict (Set.Ioo (-ε) ε)), |vv z| ≤ K)
    (hb : b = (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, vv z)
    (hDb : Db = (2 * ε)⁻¹ • ∫ z in Set.Ioo (-ε) ε, pp z)
    (hFb : ENNReal.ofReal ‖F0‖ ≤ ENNReal.ofReal C₆ *
      (ENNReal.ofReal (ε * ‖t‖) * ENNReal.ofReal ((2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, |dd z|) +
        ENNReal.ofReal |e| * ENNReal.ofReal ‖Db‖))
    (hGb : ENNReal.ofReal |G1| ≤ ENNReal.ofReal C₆ *
      (ENNReal.ofReal ε * eLpNorm dd ∞ (volume.restrict (Set.Ioo (-ε) ε)) +
        ENNReal.ofReal (‖t‖ ^ 2 * |b|) + ENNReal.ofReal (‖t‖ ^ 2))) :
    ‖F0‖ ≤ (C₆ * (K + 1) * (Cδ / 2)) * ‖t‖ ^ (1 : ℝ) * (ε + ‖t‖ ^ 2) ^ (1 - s) +
      (C₆ * (K + 1) * (Aq * Λ)) * ‖t‖ ^ (2 + σ) * (ε + ‖t‖ ^ 2) ^ (-s) ∧
    |G1| ≤ (C₆ * (K + 1) * (Cδ / 2)) * ‖t‖ ^ (0 : ℝ) * (ε + ‖t‖ ^ 2) ^ (1 - s) +
      (C₆ * (K + 1)) * ‖t‖ ^ (2 : ℝ) * (ε + ‖t‖ ^ 2) ^ (0 : ℝ) := by
  set r := ‖t‖ with hr
  set q := ε + r ^ 2 with hq
  have hr0 : 0 ≤ r := norm_nonneg t
  have hq0 : 0 < q := by positivity
  set B := K * q ^ (-s) with hB
  have hB0 : 0 ≤ B := mul_nonneg hK (Real.rpow_nonneg hq0.le _)
  have hqs : q * q ^ (-s) = q ^ (1 - s) := by
    rw [sub_eq_add_neg, Real.rpow_add hq0, Real.rpow_one]
  -- the key cancellation `ε · (δ/2ε) · K q^{-s} ≤ (Cδ/2) K q^{1-s}`
  have hkey : ε * (δ / (2 * ε) * B) ≤ Cδ / 2 * K * q ^ (1 - s) := by
    have e1 : ε * (δ / (2 * ε) * B) = δ / 2 * B := by field_simp
    rw [e1, ← hqs, hB]
    have : δ / 2 ≤ Cδ * q / 2 := by linarith
    calc δ / 2 * (K * q ^ (-s)) ≤ Cδ * q / 2 * (K * q ^ (-s)) :=
          mul_le_mul_of_nonneg_right this hB0
      _ = Cδ / 2 * K * (q * q ^ (-s)) := by ring
  have hkey0 : 0 ≤ Cδ / 2 * K * q ^ (1 - s) := by positivity
  -- fibre averages
  have havg_d : (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, |dd z| ≤ δ / (2 * ε) * B := by
    have := section5_rd_avg_le (V := ℝ) hε (fun z => |dd z|) (by
      filter_upwards [hd] with z hz
      rwa [Real.norm_eq_abs, abs_abs])
    exact (le_abs_self _).trans (by simpa [smul_eq_mul, Real.norm_eq_abs] using this)
  have havg_d0 : 0 ≤ (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, |dd z| :=
    mul_nonneg (by positivity) (integral_nonneg fun z => abs_nonneg _)
  have hDb_le : ‖Db‖ ≤ Λ * B := by
    rw [hDb]; exact section5_rd_avg_le hε pp hp
  have hb_le : |b| ≤ K := by
    have := section5_rd_avg_le (V := ℝ) hε vv hv
    rw [hb]; simpa [smul_eq_mul, Real.norm_eq_abs] using this
  have hess := section5_rd_essSup_le dd hdm hd
  -- F
  have hF1 := section5_rd_real_of_ofReal_F hC₆ (by positivity) havg_d0 (abs_nonneg e)
    (norm_nonneg Db) hFb
  have hT1 : ε * r * ((2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, |dd z|) ≤
      (K + 1) * (Cδ / 2) * r ^ (1 : ℝ) * q ^ (1 - s) := by
    rw [Real.rpow_one]
    calc ε * r * ((2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, |dd z|) ≤ ε * r * (δ / (2 * ε) * B) :=
          mul_le_mul_of_nonneg_left havg_d (by positivity)
      _ = r * (ε * (δ / (2 * ε) * B)) := by ring
      _ ≤ r * (Cδ / 2 * K * q ^ (1 - s)) := mul_le_mul_of_nonneg_left hkey hr0
      _ ≤ r * (Cδ / 2 * (K + 1) * q ^ (1 - s)) := by
          gcongr
          linarith
      _ = (K + 1) * (Cδ / 2) * r * q ^ (1 - s) := by ring
  have hT2 : |e| * ‖Db‖ ≤ (K + 1) * (Aq * Λ) * r ^ (2 + σ) * q ^ (-s) := by
    calc |e| * ‖Db‖ ≤ (Aq * r ^ (2 + σ)) * (Λ * B) :=
          mul_le_mul he hDb_le (norm_nonneg _) (by positivity)
      _ = K * (Aq * Λ) * r ^ (2 + σ) * q ^ (-s) := by rw [hB]; ring
      _ ≤ (K + 1) * (Aq * Λ) * r ^ (2 + σ) * q ^ (-s) := by
          gcongr
          linarith
  -- G̃₁
  have hGb' : ENNReal.ofReal |G1| ≤ ENNReal.ofReal C₆ *
      (ENNReal.ofReal ε * eLpNorm dd ∞ (volume.restrict (Set.Ioo (-ε) ε)) +
        ENNReal.ofReal (r ^ 2 * |b| + r ^ 2)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc]
    exact hGb
  have hG1 := section5_rd_real_of_ofReal_G hC₆ hε.le (by positivity) (by positivity) dd _ hess hGb'
  have hT3 : r ^ 2 * |b| + r ^ 2 ≤ (K + 1) * r ^ 2 := by nlinarith [sq_nonneg r]
  constructor
  · calc ‖F0‖ ≤ C₆ * (ε * r * ((2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, |dd z|) + |e| * ‖Db‖) := hF1
      _ ≤ C₆ * ((K + 1) * (Cδ / 2) * r ^ (1 : ℝ) * q ^ (1 - s) +
          (K + 1) * (Aq * Λ) * r ^ (2 + σ) * q ^ (-s)) := by gcongr
      _ = _ := by ring
  · rw [Real.rpow_zero, Real.rpow_zero, Real.rpow_two]
    calc |G1| ≤ C₆ * (ε * (δ / (2 * ε) * B) + (r ^ 2 * |b| + r ^ 2)) := hG1
      _ ≤ C₆ * (Cδ / 2 * K * q ^ (1 - s) + (K + 1) * r ^ 2) := by gcongr
      _ ≤ C₆ * (Cδ / 2 * (K + 1) * q ^ (1 - s) + (K + 1) * r ^ 2) := by
          gcongr
          linarith
      _ = _ := by ring

theorem section5_stepw_ratio_bounds {d : ℕ} (ε μ R σ σ' s K C₆ Aq Cδ Λ : ℝ)
    (t : EuclideanSpace ℝ (Fin d)) (F0 : EuclideanSpace ℝ (Fin d)) (G1 : ℝ)
    (hμ : 0 < μ) (hε : 0 < ε) (ht0 : 0 < ‖t‖) (htR : ‖t‖ ≤ R) (hK : 0 ≤ K) (hC₆ : 0 ≤ C₆)
    (hAq : 0 ≤ Aq) (hCδ : 0 ≤ Cδ) (hΛ : 0 ≤ Λ)
    (hσ'1 : σ' ≤ 1) (hσ'σ : σ' ≤ σ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hF : ‖F0‖ ≤ (C₆ * (K + 1) * (Cδ / 2)) * ‖t‖ ^ (1 : ℝ) * (ε + ‖t‖ ^ 2) ^ (1 - s) +
      (C₆ * (K + 1) * (Aq * Λ)) * ‖t‖ ^ (2 + σ) * (ε + ‖t‖ ^ 2) ^ (-s))
    (hG : |G1| ≤ (C₆ * (K + 1) * (Cδ / 2)) * ‖t‖ ^ (0 : ℝ) * (ε + ‖t‖ ^ 2) ^ (1 - s) +
      (C₆ * (K + 1)) * ‖t‖ ^ (2 : ℝ) * (ε + ‖t‖ ^ 2) ^ (0 : ℝ)) :
    ‖μ⁻¹ • F0‖ / (‖t‖ ^ σ' * (ε / μ + ‖t‖ ^ 2) ^ (1 - s)) ≤
      C₆ * (K + 1) * ((max μ 1 / μ) * ((Cδ / 2) * R ^ (1 - σ') + Aq * Λ * R ^ (σ - σ'))) ∧
    ‖μ⁻¹ * G1‖ / (‖t‖ ^ (σ' - 1) * (ε / μ + ‖t‖ ^ 2) ^ (1 - s)) ≤
      C₆ * (K + 1) * ((max μ 1 / μ) * ((Cδ / 2) * R ^ (1 - σ') + R ^ (1 + 2 * s - σ'))) := by
  set r := ‖t‖ with hr
  have hD : 0 < r ^ σ' * (ε / μ + r ^ 2) ^ (1 - s) := by positivity
  have hD' : 0 < r ^ (σ' - 1) * (ε / μ + r ^ 2) ^ (1 - s) := by positivity
  have hnF : ‖μ⁻¹ • F0‖ = ‖F0‖ / μ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hμ), inv_mul_eq_div]
  have hnG : ‖μ⁻¹ * G1‖ = |G1| / μ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hμ), inv_mul_eq_div]
  have w1 := section5_stepw_weight_le μ ε R r s σ' 1 (1 - s) (1 - σ') (C₆ * (K + 1) * (Cδ / 2))
    hμ hε ht0 htR hs0 hs1 le_rfl (by ring) (by linarith) (by positivity)
  have w2 := section5_stepw_weight_le μ ε R r s σ' (2 + σ) (-s) (σ - σ') (C₆ * (K + 1) * (Aq * Λ))
    hμ hε ht0 htR hs0 hs1 (by linarith) (by ring) (by linarith) (by positivity)
  have w3 := section5_stepw_weight_le μ ε R r s (σ' - 1) 0 (1 - s) (1 - σ')
    (C₆ * (K + 1) * (Cδ / 2)) hμ hε ht0 htR hs0 hs1 le_rfl (by ring) (by linarith) (by positivity)
  have w4 := section5_stepw_weight_le μ ε R r s (σ' - 1) 2 0 (1 + 2 * s - σ') (C₆ * (K + 1))
    hμ hε ht0 htR hs0 hs1 (by linarith) (by ring) (by linarith) (by positivity)
  constructor
  · rw [hnF]
    calc ‖F0‖ / μ / (r ^ σ' * (ε / μ + r ^ 2) ^ (1 - s))
        ≤ ((C₆ * (K + 1) * (Cδ / 2)) * r ^ (1 : ℝ) * (ε + r ^ 2) ^ (1 - s) +
            (C₆ * (K + 1) * (Aq * Λ)) * r ^ (2 + σ) * (ε + r ^ 2) ^ (-s)) / μ /
              (r ^ σ' * (ε / μ + r ^ 2) ^ (1 - s)) := by gcongr
      _ = (C₆ * (K + 1) * (Cδ / 2)) * r ^ (1 : ℝ) * (ε + r ^ 2) ^ (1 - s) / μ /
              (r ^ σ' * (ε / μ + r ^ 2) ^ (1 - s)) +
            (C₆ * (K + 1) * (Aq * Λ)) * r ^ (2 + σ) * (ε + r ^ 2) ^ (-s) / μ /
              (r ^ σ' * (ε / μ + r ^ 2) ^ (1 - s)) := by rw [add_div, add_div]
      _ ≤ C₆ * (K + 1) * (Cδ / 2) * (max μ 1 / μ) * R ^ (1 - σ') +
            C₆ * (K + 1) * (Aq * Λ) * (max μ 1 / μ) * R ^ (σ - σ') := add_le_add w1 w2
      _ = _ := by ring
  · rw [hnG]
    calc |G1| / μ / (r ^ (σ' - 1) * (ε / μ + r ^ 2) ^ (1 - s))
        ≤ ((C₆ * (K + 1) * (Cδ / 2)) * r ^ (0 : ℝ) * (ε + r ^ 2) ^ (1 - s) +
            (C₆ * (K + 1)) * r ^ (2 : ℝ) * (ε + r ^ 2) ^ (0 : ℝ)) / μ /
              (r ^ (σ' - 1) * (ε / μ + r ^ 2) ^ (1 - s)) := by gcongr
      _ = (C₆ * (K + 1) * (Cδ / 2)) * r ^ (0 : ℝ) * (ε + r ^ 2) ^ (1 - s) / μ /
              (r ^ (σ' - 1) * (ε / μ + r ^ 2) ^ (1 - s)) +
            (C₆ * (K + 1)) * r ^ (2 : ℝ) * (ε + r ^ 2) ^ (0 : ℝ) / μ /
              (r ^ (σ' - 1) * (ε / μ + r ^ 2) ^ (1 - s)) := by rw [add_div, add_div]
      _ ≤ C₆ * (K + 1) * (Cδ / 2) * (max μ 1 / μ) * R ^ (1 - σ') +
            C₆ * (K + 1) * (max μ 1 / μ) * R ^ (1 + 2 * s - σ') := add_le_add w3 w4
      _ = _ := by ring

end PaperFormalization.Internal

end
