module

public import PaperFormalization.Internal.Section8StatementsHelpers
public import PaperFormalization.Internal.Section5MainStepWAe
public import PaperFormalization.Internal.Section5WeightedBoundsForcing
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # STEPW-S (Section 8): the extra forcing term

Pieces for the `extra_G1` term `(Γ₀(t)⁻¹ − Γ₀(0)⁻¹ + Γ₁(t)⁻¹ − Γ₁(0)⁻¹) · vbar(t)`:
the Lipschitz bound of the face-bonding coefficient (`Λ/γ₀² · ‖t‖` per face) and the weighted
norm of a forcing bounded by `A ‖t‖² (ε + ‖t‖²)^{-s}` at `(σ' − 1, s)` (the oddness regime). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section5 PaperFormalization.Internal.A52

/-- Lipschitz bound of the inverse face-bonding coefficient at the origin. -/
theorem section8_face_inv_diff {d : ℕ} {R γ₀ Λ : ℝ} {Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hγ₀ : 0 < γ₀) (hB : s8FaceBonding R γ₀ Λ Γ) (i : Fin 2) (t : EuclideanSpace ℝ (Fin d))
    (ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    |(Γ i t)⁻¹ - (Γ i 0)⁻¹| ≤ Λ / γ₀ ^ 2 * ‖t‖ := by
  obtain ⟨hr, hc, hd, -⟩ := hB i
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg t) (mem_ball_zero_iff.1 ht))
  have hdiff : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, DifferentiableAt ℝ (Γ i) x :=
    fun x hx => (hc.differentiableOn one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
  have hmv := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) R).norm_image_sub_le_of_norm_fderiv_le
    hdiff hd h0 ht
  rw [sub_zero] at hmv
  rw [Real.norm_eq_abs] at hmv
  have ht1 := hr t ht
  have h01 := hr 0 h0
  have hp1 : 0 < Γ i t := lt_of_lt_of_le hγ₀ ht1.1
  have hp0 : 0 < Γ i 0 := lt_of_lt_of_le hγ₀ h01.1
  have e : (Γ i t)⁻¹ - (Γ i 0)⁻¹ = (Γ i 0 - Γ i t) / (Γ i t * Γ i 0) := by
    field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hp1 hp0), abs_sub_comm]
  rw [div_le_iff₀ (mul_pos hp1 hp0)]
  have hden : γ₀ ^ 2 ≤ Γ i t * Γ i 0 := by
    rw [sq]; exact mul_le_mul ht1.1 h01.1 hγ₀.le hp1.le
  have hΛ : 0 ≤ Λ := le_trans (norm_nonneg _) (hd 0 h0)
  calc |Γ i t - Γ i 0| ≤ Λ * ‖t‖ := hmv
    _ = Λ / γ₀ ^ 2 * ‖t‖ * γ₀ ^ 2 := by field_simp
    _ ≤ Λ / γ₀ ^ 2 * ‖t‖ * (Γ i t * Γ i 0) := by
      gcongr

/-- The `extra_G1` coefficient is bounded by `2Λ/γ₀² · ‖t‖`. -/
theorem section8_extra_coeff {d : ℕ} {R γ₀ Λ : ℝ} {Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hγ₀ : 0 < γ₀) (hB : s8FaceBonding R γ₀ Λ Γ) (t : EuclideanSpace ℝ (Fin d))
    (ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    |(Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹| ≤ 2 * Λ / γ₀ ^ 2 * ‖t‖ := by
  have h0 := section8_face_inv_diff hγ₀ hB 0 t ht
  have h1 := section8_face_inv_diff hγ₀ hB 1 t ht
  have e : (Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹ =
      ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹) + ((Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have : 2 * Λ / γ₀ ^ 2 * ‖t‖ = Λ / γ₀ ^ 2 * ‖t‖ + Λ / γ₀ ^ 2 * ‖t‖ := by ring
  linarith

/-- Weighted norm at `(σ' − 1, s)` of a `μ⁻¹`-scaled forcing bounded by `A ‖t‖² (ε + ‖t‖²)^{-s}`. -/
theorem section8_stepws_quad_weight {d : ℕ} (R ε μ σ' s A : ℝ) (hR : 0 < R) (hε : 0 < ε) (hμ : 0 < μ)
    (hσ' : σ' ≤ 1) (hs0 : 0 ≤ s) (hA : 0 ≤ A) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)))
    (hbd : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)),
      ‖t‖ < R / 2 → |g t| ≤ A * ‖t‖ ^ 2 * (ε + ‖t‖ ^ 2) ^ (-s)) :
    section5WeightedNorm (ε / μ) (div_pos hε hμ) (σ' - 1) s (Metric.ball 0 (R / 2))
      (fun t => μ⁻¹ * g t) ≤
      ENNReal.ofReal (μ⁻¹ * A * (min μ 1) ^ (-s) * R ^ (1 - σ')) := by
  have hm : 0 < min μ 1 := lt_min hμ one_pos
  refine section5_stepw_weightedNorm_le R (ε / μ) (σ' - 1) s _ hR (div_pos hε hμ)
    (fun t => μ⁻¹ * g t) (hg.const_mul μ⁻¹) ?_
  filter_upwards [hbd] with t ht htR ht0
  have hr : 0 < ‖t‖ := norm_pos_iff.2 ht0
  set r := ‖t‖ with hrdef
  have hq' : 0 < ε / μ + r ^ 2 := by positivity
  have hD : 0 < r ^ (σ' - 1) * (ε / μ + r ^ 2) ^ (1 - s) := by positivity
  rw [div_le_iff₀ hD]
  have hb := ht htR
  have hq : min μ 1 * (ε / μ + r ^ 2) ≤ ε + r ^ 2 := by
    have h1 : min μ 1 * (ε / μ) ≤ μ * (ε / μ) := by gcongr; exact min_le_left _ _
    have h2 : min μ 1 * r ^ 2 ≤ 1 * r ^ 2 := by gcongr; exact min_le_right _ _
    have h3 : μ * (ε / μ) = ε := by field_simp
    nlinarith
  have hqs : (ε + r ^ 2) ^ (-s) ≤ (min μ 1) ^ (-s) * (ε / μ + r ^ 2) ^ (-s) := by
    rw [← Real.mul_rpow hm.le hq'.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hq (by linarith)
  have hr1 : R ^ (σ' - 1) ≤ r ^ (σ' - 1) :=
    Real.rpow_le_rpow_of_nonpos hr (by linarith) (by linarith)
  have hRR : R ^ (1 - σ') * R ^ (σ' - 1) = 1 := by
    rw [← Real.rpow_add hR]; simp
  have hrq : r ^ 2 ≤ ε / μ + r ^ 2 := by
    have : 0 ≤ ε / μ := by positivity
    linarith
  have hq1 : (ε / μ + r ^ 2) ^ (1 - s) = (ε / μ + r ^ 2) * (ε / μ + r ^ 2) ^ (-s) := by
    rw [sub_eq_add_neg, Real.rpow_add hq', Real.rpow_one]
  have hqs0 : 0 ≤ (ε / μ + r ^ 2) ^ (-s) := by positivity
  have hnn : 0 ≤ (min μ 1) ^ (-s) := by positivity
  have hkey : r ^ 2 ≤ R ^ (1 - σ') * (r ^ (σ' - 1) * (ε / μ + r ^ 2)) := by
    have : (ε / μ + r ^ 2) ≤ R ^ (1 - σ') * (r ^ (σ' - 1) * (ε / μ + r ^ 2)) := by
      have h1 : 1 ≤ R ^ (1 - σ') * r ^ (σ' - 1) := by
        calc (1 : ℝ) = R ^ (1 - σ') * R ^ (σ' - 1) := hRR.symm
          _ ≤ R ^ (1 - σ') * r ^ (σ' - 1) := by gcongr
      nlinarith
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hμ), hq1]
  have key2 : r ^ 2 * (ε / μ + r ^ 2) ^ (-s) ≤
      R ^ (1 - σ') * (r ^ (σ' - 1) * ((ε / μ + r ^ 2) * (ε / μ + r ^ 2) ^ (-s))) := by
    calc r ^ 2 * (ε / μ + r ^ 2) ^ (-s) ≤
        (R ^ (1 - σ') * (r ^ (σ' - 1) * (ε / μ + r ^ 2))) * (ε / μ + r ^ 2) ^ (-s) := by gcongr
      _ = _ := by ring
  calc μ⁻¹ * |g t| ≤ μ⁻¹ * (A * r ^ 2 * (ε + r ^ 2) ^ (-s)) := by gcongr
    _ ≤ μ⁻¹ * (A * r ^ 2 * ((min μ 1) ^ (-s) * (ε / μ + r ^ 2) ^ (-s))) := by gcongr
    _ = μ⁻¹ * A * (min μ 1) ^ (-s) * (r ^ 2 * (ε / μ + r ^ 2) ^ (-s)) := by ring
    _ ≤ μ⁻¹ * A * (min μ 1) ^ (-s) *
        (R ^ (1 - σ') * (r ^ (σ' - 1) * ((ε / μ + r ^ 2) * (ε / μ + r ^ 2) ^ (-s)))) := by
      gcongr
    _ = μ⁻¹ * A * (min μ 1) ^ (-s) * R ^ (1 - σ') *
        (r ^ (σ' - 1) * ((ε / μ + r ^ 2) * (ε / μ + r ^ 2) ^ (-s))) := by ring

/-- Weighted norm of the `μ⁻¹`-scaled extra forcing: first-order regime (`σ' ≤ 2s`, bound `A₁‖t‖`) or
oddness regime (`2s < σ'`, bound `A₂‖t‖²(ε+‖t‖²)^{-s}`). -/
theorem section8_stepws_extra_weight {d : ℕ} (R ε μ σ' s A₁ A₂ : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (hμ : 0 < μ) (hσ' : σ' ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)))
    (hb1 : σ' ≤ 2 * s → ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)),
      ‖t‖ < R / 2 → |g t| ≤ A₁ * ‖t‖)
    (hb2 : 2 * s < σ' → ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)),
      ‖t‖ < R / 2 → |g t| ≤ A₂ * ‖t‖ ^ 2 * (ε + ‖t‖ ^ 2) ^ (-s)) :
    section5WeightedNorm (ε / μ) (div_pos hε hμ) (σ' - 1) s (Metric.ball 0 (R / 2))
      (fun t => μ⁻¹ * g t) ≤
      ENNReal.ofReal (μ⁻¹ * A₁ * (R / 2) ^ (0 - σ' + 2 * s) +
        μ⁻¹ * A₂ * (min μ 1) ^ (-s) * R ^ (1 - σ')) := by
  have hm : 0 < min μ 1 := lt_min hμ one_pos
  have hR2 : 0 < R / 2 := by positivity
  have hT1 : 0 ≤ μ⁻¹ * A₁ * (R / 2) ^ (0 - σ' + 2 * s) := by
    have := Real.rpow_pos_of_pos hR2 (0 - σ' + 2 * s)
    positivity
  have hT2 : 0 ≤ μ⁻¹ * A₂ * (min μ 1) ^ (-s) * R ^ (1 - σ') := by
    have := Real.rpow_pos_of_pos hR (1 - σ')
    have := Real.rpow_pos_of_pos hm (-s)
    positivity
  by_cases hc : σ' ≤ 2 * s
  · have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2) ⊆ Metric.ball 0 R :=
      Metric.ball_subset_ball (by linarith)
    have hsd : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2) \ {0}) ≤
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
      Measure.restrict_mono (Set.sdiff_subset.trans hsub) le_rfl
    have hw := section5_power_forcing_weight d (R / 2) (ε / μ) hR2 (div_pos hε hμ) 0 σ' s
      (μ⁻¹ * A₁) (fun t => μ⁻¹ * g t) (by positivity) hs0 hs1 (by linarith)
      ((hg.const_mul μ⁻¹).mono_measure hsd) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hb1 hc),
          ae_restrict_mem (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := R / 2))]
          with t ht htm
        have htm' : ‖t‖ < R / 2 := by simpa using htm
        rw [abs_mul, abs_of_pos (inv_pos.2 hμ), add_zero, Real.rpow_one]
        have := ht htm'
        calc μ⁻¹ * |g t| ≤ μ⁻¹ * (A₁ * ‖t‖) := by gcongr
          _ = μ⁻¹ * A₁ * ‖t‖ := by ring)
    exact hw.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · have hq := section8_stepws_quad_weight R ε μ σ' s A₂ hR hε hμ hσ' hs0 hA₂ g hg
      (hb2 (not_le.1 hc))
    exact hq.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- Weighted norm of the `μ⁻¹`-scaled `G̃₂` in both resonance cases (first-order constant `κ`). -/
theorem section8_stepws_G2_weight {d : ℕ} {R ε μ μγ C₆ κ σ' s : ℝ} {β : ℝ≥0} (hR : 0 < R) (hε : 0 < ε)
    (hμ : 0 < μ) (hC₆ : 0 ≤ C₆) (hκ : 0 ≤ κ) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2)
    (hres1 : μγ ≠ 1 → σ' ≤ (β : ℝ) + 2 * s) (hres2 : μγ = 1 → σ' ≤ 2 * s)
    (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (hG : AEStronglyMeasurable G (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ {0})))
    (h1 : μγ ≠ 1 → ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R),
      |G t| ≤ C₆ * ‖t‖ ^ (1 + (β : ℝ)))
    (h2 : μγ = 1 → ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R),
      |G t| ≤ κ * ‖t‖) :
    section5WeightedNorm (ε / μ) (div_pos hε hμ) (σ' - 1) s (Metric.ball 0 R) (fun t => μ⁻¹ * G t) ≤
      ENNReal.ofReal (μ⁻¹ * C₆ * R ^ ((β : ℝ) - σ' + 2 * s) + μ⁻¹ * κ * R ^ (0 - σ' + 2 * s)) := by
  have hA : 0 ≤ μ⁻¹ * C₆ * R ^ ((β : ℝ) - σ' + 2 * s) := by
    have := Real.rpow_pos_of_pos hR ((β : ℝ) - σ' + 2 * s)
    positivity
  have hB : 0 ≤ μ⁻¹ * κ * R ^ (0 - σ' + 2 * s) := by
    have := Real.rpow_pos_of_pos hR (0 - σ' + 2 * s)
    positivity
  by_cases hc : μγ = 1
  · have hw := section5_power_forcing_weight d R (ε / μ) hR (div_pos hε hμ) 0 σ' s (μ⁻¹ * κ)
      (fun t => μ⁻¹ * G t) (by positivity) hs0 hs (by linarith [hres2 hc]) (hG.const_mul μ⁻¹) (by
        filter_upwards [h2 hc] with t ht
        rw [abs_mul, abs_of_pos (inv_pos.2 hμ), add_zero, Real.rpow_one]
        calc μ⁻¹ * |G t| ≤ μ⁻¹ * (κ * ‖t‖) := by gcongr
          _ = μ⁻¹ * κ * ‖t‖ := by ring)
    exact hw.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · have hw := section5_power_forcing_weight d R (ε / μ) hR (div_pos hε hμ) (β : ℝ) σ' s (μ⁻¹ * C₆)
      (fun t => μ⁻¹ * G t) (by positivity) hs0 hs (by linarith [hres1 hc]) (hG.const_mul μ⁻¹) (by
        filter_upwards [h1 hc] with t ht
        rw [abs_mul, abs_of_pos (inv_pos.2 hμ)]
        calc μ⁻¹ * |G t| ≤ μ⁻¹ * (C₆ * ‖t‖ ^ (1 + (β : ℝ))) := by gcongr
          _ = μ⁻¹ * C₆ * ‖t‖ ^ (1 + (β : ℝ)) := by ring)
    exact hw.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- The fibre average of a function bounded by `K` on the fibre is bounded by `K`. -/
theorem section8_fibre_avg_le {ε K : ℝ} (hε : 0 < ε) (f : ℝ → ℝ)
    (hf : ∀ᵐ z ∂(volume.restrict (Set.Ioo (-ε) ε)), |f z| ≤ K) :
    |(2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, f z| ≤ K := by
  have hI := norm_setIntegral_le_of_norm_le_const_ae (μ := (volume : Measure ℝ)) (s := Set.Ioo (-ε) ε)
    (f := f) (C := K) (by simp) (by simpa [Real.norm_eq_abs] using hf)
  have hv : (volume : Measure ℝ).real (Set.Ioo (-ε) ε) = 2 * ε := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
  rw [hv] at hI
  rw [Real.norm_eq_abs] at hI
  rw [abs_mul, abs_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < 2 * ε))]
  rw [inv_mul_le_iff₀ (by linarith : (0 : ℝ) < 2 * ε)]
  linarith

/-- The `extra_G1` coefficient is a.e. strongly measurable on the ball. -/
theorem section8_extra_coeff_aesm {d : ℕ} {R γ₀ Λ : ℝ} {Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hγ₀ : 0 < γ₀) (hB : s8FaceBonding R γ₀ Λ Γ) :
    AEStronglyMeasurable (fun t => (Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
  have hc : ∀ i, ContinuousOn (fun t => (Γ i t)⁻¹) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
    intro i
    refine ContinuousOn.inv₀ ((hB i).2.1.continuousOn) (fun t ht => ?_)
    exact (lt_of_lt_of_le hγ₀ ((hB i).1 t ht).1).ne'
  have : ContinuousOn (fun t => (Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
    (((hc 0).sub continuousOn_const).add (hc 1)).sub continuousOn_const
  exact this.aestronglyMeasurable measurableSet_ball

end PaperFormalization.Internal

end
