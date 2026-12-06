module

public import PaperFormalization.Frozen.DongLiAssumptionIdentity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! C¹,β geometry for the Dong–Li chart and identity-coefficient assumptions. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators
namespace PaperFormalization.Internal

theorem dongli_c1beta_identity_oscillation (d : ℕ) (r θ : ℝ)
    (hr : 0 < r) (hθ : 0 ≤ θ) : dongli_identity_oscillation d r θ := by
  intro i j
  have hvol : (volume (Metric.ball (0 : dongli_E (d - 1)) r)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2
      ⟨(Metric.measure_ball_pos _ _ hr).ne', measure_ball_lt_top.ne⟩
  have havg : (∫ _z in Metric.ball (0 : dongli_E (d - 1)) r,
      (if i = j then (1 : ℝ) else 0)) /
      (volume (Metric.ball (0 : dongli_E (d - 1)) r)).toReal =
        if i = j then 1 else 0 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
    split_ifs <;> simp [hvol]
  rw [havg]
  simpa using hθ

/-- A coordinate isometry exists in every positive dimension, even for empty boundary. -/
theorem dongli_c1beta_coordinates_exist {d : ℕ} (hd : 1 ≤ d) :
    Nonempty (dongli_E d ≃ₗᵢ[ℝ] dongli_Y d) := by
  have hdim : Module.finrank ℝ (dongli_Y d) = d := by
    rw [(WithLp.linearEquiv 2 ℝ (dongli_E (d - 1) × ℝ)).finrank_eq]
    simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin,
      Module.finrank_self]
    omega
  exact ⟨((stdOrthonormalBasis ℝ (dongli_Y d)).reindex (finCongr hdim)).repr.symm⟩

theorem dongli_c1beta_strip_scaling {d : ℕ} (hd : 1 ≤ d)
    (β : ℝ≥0) (K r : ℝ) (_hK : 0 ≤ K) (hr : 0 < r) :
    volume (Metric.ball (0 : dongli_E (d - 1)) r) *
      ENNReal.ofReal (2 * (K * r ^ (1 + (β : ℝ)))) =
      ENNReal.ofReal (2 * K * r ^ (β : ℝ) *
        (volume (Metric.ball (0 : dongli_E (d - 1)) 1)).toReal * r ^ d) := by
  have hunit : volume (Metric.ball (0 : dongli_E (d - 1)) 1) =
      ENNReal.ofReal (volume (Metric.ball (0 : dongli_E (d - 1)) 1)).toReal := by
    rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  rw [Measure.addHaar_ball_of_pos volume (0 : dongli_E (d - 1)) hr]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  conv_lhs => rw [hunit]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.rpow_add hr, Real.rpow_one]
  have hp : r ^ (d - 1) * r = r ^ d := by
    rw [← pow_succ]
    congr 1
    omega
  calc
    r ^ (d - 1) * (volume (Metric.ball (0 : dongli_E (d - 1)) 1)).toReal *
        (2 * (K * (r * r ^ (β : ℝ)))) =
      2 * K * r ^ (β : ℝ) * (volume (Metric.ball (0 : dongli_E (d - 1)) 1)).toReal *
        (r ^ (d - 1) * r) := by ring
    _ = _ := by rw [hp]

/-- Choosing a small radius uses only β>0; M is fixed beforehand. -/
theorem dongli_c1beta_scale {d : ℕ} (hd : 1 ≤ d) (β : ℝ≥0) (hβ : 0 < β)
    (M K ρ θ : ℝ) (hM : 1 ≤ M) (hK : 0 < K) (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ ∀ r : ℝ, 0 < r → r ≤ R →
      let δ := K * r ^ (1 + (β : ℝ))
      r < ρ ∧ 0 ≤ δ ∧ 2 * δ < M * r ∧ 2 * M * r + δ < ρ ∧
      volume (Metric.ball (0 : dongli_E (d - 1)) r) * ENNReal.ofReal (2 * δ) ≤
        ENNReal.ofReal θ * volume (Metric.ball (0 : dongli_E d) r) := by
  let a := (volume (Metric.ball (0 : dongli_E (d - 1)) 1)).toReal
  let b := (volume (Metric.ball (0 : dongli_E d) 1)).toReal
  have hb : 0 < b := ENNReal.toReal_pos
    (Metric.measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have ht : Filter.Tendsto (fun r : ℝ => r ^ (β : ℝ)) (nhds 0) (nhds 0) := by
    exact Filter.tendsto_id.rpow_const_nhds_zero (show (0 : ℝ) < (β : ℝ) by exact_mod_cast hβ)
  have ht₁ : Filter.Tendsto (fun r : ℝ => 2 * K * r ^ (β : ℝ)) (nhds 0) (nhds 0) := by
    simpa using ht.const_mul (2 * K)
  have ht₂ : Filter.Tendsto (fun r : ℝ => 2 * K * r ^ (β : ℝ) * a) (nhds 0) (nhds 0) := by
    simpa using ht₁.mul_const a
  have ht₃ : Filter.Tendsto (fun r : ℝ => 2 * M * r + K * r ^ (1 + (β : ℝ)))
      (nhds 0) (nhds 0) := by
    have hp : Filter.Tendsto (fun r : ℝ => r ^ (1 + (β : ℝ))) (nhds 0) (nhds 0) :=
      Filter.tendsto_id.rpow_const_nhds_zero (by positivity)
    simpa using ((Filter.tendsto_id.const_mul (2 * M)).add (hp.const_mul K))
  have he : ∀ᶠ r : ℝ in nhds 0,
      r < ρ ∧ 2 * K * r ^ (β : ℝ) < M ∧
      2 * M * r + K * r ^ (1 + (β : ℝ)) < ρ ∧
      2 * K * r ^ (β : ℝ) * a < θ * b := by
    filter_upwards [Iio_mem_nhds hρ, ht₁.eventually (Iio_mem_nhds (by linarith only [hM])),
      ht₃.eventually (Iio_mem_nhds hρ), ht₂.eventually (Iio_mem_nhds (mul_pos hθ hb))]
      with r hr h₁ h₂ h₃
    exact ⟨hr, h₁, h₂, h₃⟩
  obtain ⟨ε, hε, hεprop⟩ := Metric.eventually_nhds_iff.mp he
  let R := min 1 (ε / 2)
  have hR : 0 < R := lt_min zero_lt_one (half_pos hε)
  refine ⟨R, hR, min_le_left _ _, ?_⟩
  intro r hr hrR
  have hre : dist r 0 < ε := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hr]
    exact lt_of_le_of_lt (hrR.trans (min_le_right _ _)) (by linarith only [hε])
  obtain ⟨hrr, hsmall, hheight, hvol⟩ := hεprop hre
  dsimp only
  refine ⟨hrr, by positivity, ?_, hheight, ?_⟩
  · have hh := mul_lt_mul_of_pos_right hsmall hr
    rw [Real.rpow_add hr, Real.rpow_one]
    nlinarith only [hh]
  · rw [dongli_c1beta_strip_scaling hd β K r hK.le hr,
      Measure.addHaar_ball_of_pos volume (0 : dongli_E d) hr]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    have hunit : volume (Metric.ball (0 : dongli_E d) 1) = ENNReal.ofReal b := by
      exact (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    rw [hunit, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hθ.le]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [a, b] at hvol ⊢
    nlinarith only [mul_le_mul_of_nonneg_right hvol.le (pow_nonneg hr.le d)]
end PaperFormalization.Internal

end
