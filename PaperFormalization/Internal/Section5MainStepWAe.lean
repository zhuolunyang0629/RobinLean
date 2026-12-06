module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section5WeightedNorm
public import PaperFormalization.Internal.Section4BoundsGeometry
public import PaperFormalization.Internal.Section5UHReducedWeights
public import PaperFormalization.Internal.Section5UHReducedPointwise
public import PaperFormalization.Internal.Section5MainStepWPointwise

/-! # Theorems 1.1/1.5, weighted step: almost-everywhere weighted bounds

* `section5_stepw_weightedNorm_le`: an a.e. bound of the weighted ratio on `ball 0 (R/2) \ {0}`
  bounds `section5WeightedNorm` (measurability from the forcing);
* `section5_stepw_const_exists`: the constant of the weighted step (depends on μ, R₀, σ, σ', s, M and the
  N02 constant `Aq` only);
* `section5_stepw_pointwise_ae`: for a.e. `t` with `|t| < R₀/2`, the two weighted ratios and a
  uniform bound for `G̃₁`, from the Lemma 5.6 package bounds and the fibre facts. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal
open PaperFormalization PaperFormalization.Section4

namespace PaperFormalization.Internal

theorem section5_stepw_weightedNorm_le {d : ℕ} {E' : Type*} [NormedAddCommGroup E']
    (R c α s B : ℝ) (hR : 0 < R) (hc : 0 < c) (F : EuclideanSpace ℝ (Fin d) → E')
    (hFm : AEStronglyMeasurable F (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)))
    (hmain : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)),
      ‖t‖ < R / 2 → t ≠ 0 → ‖F t‖ / (‖t‖ ^ α * (c + ‖t‖ ^ 2) ^ (1 - s)) ≤ B) :
    Section5.section5WeightedNorm c hc α s (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2)) F ≤
      ENNReal.ofReal B := by
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2) \ {0} ⊆ Metric.ball 0 R :=
    Set.sdiff_subset.trans (Metric.ball_subset_ball (by linarith))
  have hS : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2) \ {0}) ≤
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
    Measure.restrict_mono hsub le_rfl
  have hm : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2) \ {0}) :=
    measurableSet_ball.diff (measurableSet_singleton 0)
  unfold Section5.section5WeightedNorm
  have hmeas : AEStronglyMeasurable (fun t : EuclideanSpace ℝ (Fin d) =>
      ‖F t‖ / (‖t‖ ^ α * (c + ‖t‖ ^ 2) ^ (1 - s)))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2) \ {0})) :=
    section5_rd_weight_aesm _ (hFm.norm.aemeasurable.mono_measure hS) _ _ _
  rw [eLpNorm_exponent_top hmeas]
  refine eLpNormEssSup_le_of_ae_bound ?_
  have h1 := ae_restrict_of_ae_restrict_of_subset hsub hmain
  filter_upwards [h1, ae_restrict_mem hm] with t ht htm
  have ht' : ‖t‖ < R / 2 := by simpa using htm.1
  have hnn : 0 ≤ ‖F t‖ / (‖t‖ ^ α * (c + ‖t‖ ^ 2) ^ (1 - s)) :=
    div_nonneg (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (by positivity) _))
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact ht ht' htm.2

theorem section5_stepw_const_exists (μ R₀ Aq σ σ' s : ℝ) (M : Fin 2 → ℝ) (hμ : 0 < μ)
    (hR₀ : 0 < R₀) (hAq : 0 < Aq) (hM : ∀ i, 0 ≤ M i) :
    ∃ C Cδ Λ : ℝ, 0 < C ∧ Cδ = 1 + μ + Aq * R₀ ^ σ ∧ Λ = 1 + M 0 + 2 * M 1 ∧
      (max μ 1 / μ) * ((Cδ / 2) * R₀ ^ (1 - σ') + Aq * Λ * R₀ ^ (σ - σ')) ≤ C ∧
      (max μ 1 / μ) * ((Cδ / 2) * R₀ ^ (1 - σ') + R₀ ^ (1 + 2 * s - σ')) ≤ C := by
  have hM0 : 0 ≤ M 0 := hM 0
  have hM1 : 0 ≤ M 1 := hM 1
  have hX : 0 ≤ (max μ 1 / μ) * (((1 + μ + Aq * R₀ ^ σ) / 2) * R₀ ^ (1 - σ') +
      Aq * (1 + M 0 + 2 * M 1) * R₀ ^ (σ - σ')) := by positivity
  have hY : 0 ≤ (max μ 1 / μ) * (((1 + μ + Aq * R₀ ^ σ) / 2) * R₀ ^ (1 - σ') +
      R₀ ^ (1 + 2 * s - σ')) := by positivity
  refine ⟨(max μ 1 / μ) * (((1 + μ + Aq * R₀ ^ σ) / 2) * R₀ ^ (1 - σ') +
      Aq * (1 + M 0 + 2 * M 1) * R₀ ^ (σ - σ')) + (max μ 1 / μ) * (((1 + μ + Aq * R₀ ^ σ) / 2) *
      R₀ ^ (1 - σ') + R₀ ^ (1 + 2 * s - σ')) + 1, 1 + μ + Aq * R₀ ^ σ, 1 + M 0 + 2 * M 1,
      by linarith, rfl, rfl, by linarith, by linarith⟩

theorem section5_stepw_rpow_le_one_add (q a : ℝ) (hq : 0 ≤ q) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    q ^ a ≤ 1 + q := by
  rcases le_total q 1 with h | h
  · have := Real.rpow_le_one hq h ha0
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h ha1
    rw [Real.rpow_one] at this
    linarith

theorem section5_stepw_G2_le (μγ C₆ β r R₀ g k0 k1 : ℝ) (hC₆ : 0 ≤ C₆) (hβ : 0 ≤ β)
    (hr0 : 0 ≤ r) (hr : r ≤ R₀)
    (h1 : μγ ≠ 1 → |g| ≤ C₆ * r ^ (1 + β)) (h2 : μγ = 1 → |g| ≤ C₆ * (1 / k0 + 1 / k1) * r) :
    |g| ≤ C₆ * R₀ ^ (1 + β) + |C₆ * (1 / k0 + 1 / k1)| * R₀ := by
  have hR0 : 0 ≤ R₀ := hr0.trans hr
  have hA : 0 ≤ C₆ * R₀ ^ (1 + β) := mul_nonneg hC₆ (Real.rpow_nonneg hR0 _)
  have hB : 0 ≤ |C₆ * (1 / k0 + 1 / k1)| * R₀ := mul_nonneg (abs_nonneg _) hR0
  by_cases hres : μγ = 1
  · have e := h2 hres
    have : C₆ * (1 / k0 + 1 / k1) * r ≤ |C₆ * (1 / k0 + 1 / k1)| * R₀ :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg hr0]
        exact mul_le_mul_of_nonneg_left hr (abs_nonneg _))
    linarith
  · have e := h1 hres
    have : C₆ * r ^ (1 + β) ≤ C₆ * R₀ ^ (1 + β) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr0 hr (by linarith)) hC₆
    linarith

theorem section5_stepw_pointwise_ae {n : ℕ}
    (μ R₀ ε c₁ c₂ K C₆ Aq Cδ Λ C s σ' : ℝ) (σ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hε : 0 < ε) (hc₁ : 0 < c₁) (hK : 0 ≤ K) (hC₆ : 0 ≤ C₆)
    (hM : ∀ i, 0 ≤ M i) (hAq : 0 < Aq)
    (hCδd : Cδ = 1 + μ + Aq * R₀ ^ (σ : ℝ)) (hΛd : Λ = 1 + M 0 + 2 * M 1)
    (hσ'1 : σ' ≤ 1) (hσ'σ : σ' ≤ σ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hCF : (max μ 1 / μ) * ((Cδ / 2) * R₀ ^ (1 - σ') + Aq * Λ * R₀ ^ ((σ : ℝ) - σ')) ≤ C)
    (hCG : (max μ 1 / μ) * ((Cδ / 2) * R₀ ^ (1 - σ') + R₀ ^ (1 + 2 * s - σ')) ≤ C)
    (h : Fin 2 → section4C2Graph (n - 1) R₀)
    (hgeom : Section3.section3_graph_geometry R₀ c₁ c₂ (fun i => (h i).val))
    (hnorm : ∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (he : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      |(h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2| ≤ Aq * ‖t‖ ^ (2 + (σ : ℝ)))
    (b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (Db F₀ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (G₁ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (dd vv : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ)
    (pp : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin (n - 1)))
    (hpt : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀)),
      b t = (2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, vv t z) ∧
      Db t = (2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, pp t z) ∧
      ENNReal.ofReal ‖F₀ t‖ ≤ ENNReal.ofReal C₆ *
        (ENNReal.ofReal (ε * ‖t‖) * ENNReal.ofReal ((2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, |dd t z|)) +
          ENNReal.ofReal |(h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2| * ENNReal.ofReal ‖Db t‖) ∧
      ENNReal.ofReal |G₁ t| ≤ ENNReal.ofReal C₆ *
        (ENNReal.ofReal ε * eLpNorm (dd t) ∞ (volume.restrict (Set.Ioo (-ε) ε)) +
          ENNReal.ofReal (‖t‖ ^ 2 * |b t|) + ENNReal.ofReal (‖t‖ ^ 2)))
    (hFib : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀)),
      ‖t‖ < R₀ / 2 → ∀ᵐ z ∂(volume.restrict (Set.Ioo (-ε) ε)),
        |vv t z| ≤ K ∧
        |dd t z| ≤ (|ε + (h 0).val t - (h 1).val t| / (2 * ε)) * (K * (ε + ‖t‖ ^ 2) ^ (-s)) ∧
        ‖pp t z‖ ≤ (1 + ‖fderiv ℝ (h 0).val t‖ + 2 * ‖fderiv ℝ (h 1).val t‖) *
          (K * (ε + ‖t‖ ^ 2) ^ (-s)))
    (hdae : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀)),
      AEStronglyMeasurable (dd t) (volume.restrict (Set.Ioo (-ε) ε))) :
    ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀)),
      ‖t‖ < R₀ / 2 →
      (t ≠ 0 →
        ‖μ⁻¹ • F₀ t‖ / (‖t‖ ^ σ' * (ε / μ + ‖t‖ ^ 2) ^ (1 - s)) ≤ C * C₆ * (K + 1) ∧
        ‖μ⁻¹ * G₁ t‖ / (‖t‖ ^ (σ' - 1) * (ε / μ + ‖t‖ ^ 2) ^ (1 - s)) ≤ C * C₆ * (K + 1)) ∧
      |G₁ t| ≤ C₆ * (K + 1) * (Cδ / 2) * (1 + (ε + R₀ ^ 2)) + C₆ * (K + 1) * R₀ ^ 2 := by
  filter_upwards [hpt, hFib, hdae, ae_restrict_mem (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin (n - 1)))) (ε := R₀))] with t hp hf hdt htB htR
  obtain ⟨hbt, hDbt, hFb, hGb⟩ := hp
  have htR' : ‖t‖ < R₀ := by rw [mem_ball_zero_iff] at htB; exact htB
  have hf' := hf htR
  have hgap0 : c₁ * ‖t‖ ^ 2 ≤ (h 0).val t - (h 1).val t := hgeom.2.1 t htB
  have hδ0 : 0 ≤ ε + (h 0).val t - (h 1).val t := by
    have := mul_nonneg hc₁.le (sq_nonneg ‖t‖)
    linarith
  have he1 := he t htB
  have hRσ : 0 ≤ R₀ ^ (σ : ℝ) := Real.rpow_nonneg hR₀.le _
  have hrσ : ‖t‖ ^ (2 + (σ : ℝ)) ≤ ‖t‖ ^ 2 * R₀ ^ (σ : ℝ) := by
    rcases (norm_nonneg t).eq_or_lt with h0 | hr0
    · rw [← h0, Real.zero_rpow (by positivity)]
      positivity
    · rw [Real.rpow_add hr0, Real.rpow_two]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hr0.le htR'.le σ.coe_nonneg) (sq_nonneg _)
  have hδq : ε + (h 0).val t - (h 1).val t ≤ Cδ * (ε + ‖t‖ ^ 2) :=
    section5_rd_delta_bound ε μ ‖t‖ ((h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2) Aq (R₀ ^ (σ : ℝ))
      Cδ _ hε hμ hAq hRσ (by ring)
      ((abs_le.1 he1).2.trans (mul_le_mul_of_nonneg_left hrσ hAq.le)) hCδd
  have hder : ∀ i, ‖fderiv ℝ (h i).val t‖ ≤ M i := fun i =>
    (section4_c2_graph_deriv_norm_bounds σ (h i) (M i) (hM i) (hnorm i) (hgeom.1 i).2.1 htB).2
  have hΛ0 : 0 ≤ Λ := by rw [hΛd]; linarith [hM 0, hM 1]
  have hCδ0 : 0 ≤ Cδ := by rw [hCδd]; positivity
  have hKq : 0 ≤ K * (ε + ‖t‖ ^ 2) ^ (-s) := mul_nonneg hK (Real.rpow_nonneg (by positivity) _)
  have hbd := section5_stepw_fibre_bounds ε (σ : ℝ) s K C₆ Aq Cδ Λ t (dd t) (vv t) (pp t) (F₀ t)
    (Db t) (G₁ t) ((h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2) (ε + (h 0).val t - (h 1).val t) (b t)
    hε hK hC₆ hAq.le hCδ0 hΛ0 hδ0 hδq he1 hdt
    (by
      filter_upwards [hf'] with z hz
      have := hz.2.1
      rwa [abs_of_nonneg hδ0] at this)
    (by
      filter_upwards [hf'] with z hz
      refine hz.2.2.trans (mul_le_mul_of_nonneg_right ?_ hKq)
      rw [hΛd]
      linarith [hder 0, hder 1, hM 0, hM 1])
    (by filter_upwards [hf'] with z hz using hz.1)
    hbt hDbt hFb hGb
  obtain ⟨hbF, hbG⟩ := hbd
  have hK1 : 0 ≤ C₆ * (K + 1) := mul_nonneg hC₆ (by linarith)
  refine ⟨fun ht0 => ?_, ?_⟩
  · have hr := section5_stepw_ratio_bounds ε μ R₀ (σ : ℝ) σ' s K C₆ Aq Cδ Λ t (F₀ t) (G₁ t) hμ hε
      (norm_pos_iff.2 ht0) htR'.le hK hC₆ hAq.le hCδ0 hΛ0 hσ'1 hσ'σ hs0 hs1 hbF hbG
    constructor
    · refine hr.1.trans ?_
      calc C₆ * (K + 1) * ((max μ 1 / μ) * ((Cδ / 2) * R₀ ^ (1 - σ') + Aq * Λ * R₀ ^ ((σ : ℝ) - σ')))
          ≤ C₆ * (K + 1) * C := mul_le_mul_of_nonneg_left hCF hK1
        _ = C * C₆ * (K + 1) := by ring
    · refine hr.2.trans ?_
      calc C₆ * (K + 1) * ((max μ 1 / μ) * ((Cδ / 2) * R₀ ^ (1 - σ') + R₀ ^ (1 + 2 * s - σ')))
          ≤ C₆ * (K + 1) * C := mul_le_mul_of_nonneg_left hCG hK1
        _ = C * C₆ * (K + 1) := by ring
  · simp only [Real.rpow_zero, Real.rpow_two, mul_one] at hbG
    have hq1 : (ε + ‖t‖ ^ 2) ^ (1 - s) ≤ 1 + (ε + R₀ ^ 2) := by
      refine (section5_stepw_rpow_le_one_add _ _ (by positivity) (by linarith) (by linarith)).trans ?_
      have : ‖t‖ ^ 2 ≤ R₀ ^ 2 := by nlinarith [norm_nonneg t]
      linarith
    have ht2 : ‖t‖ ^ 2 ≤ R₀ ^ 2 := by nlinarith [norm_nonneg t]
    have hc0 : 0 ≤ C₆ * (K + 1) * (Cδ / 2) := by positivity
    exact hbG.trans (add_le_add (mul_le_mul_of_nonneg_left hq1 hc0)
      (mul_le_mul_of_nonneg_left ht2 hK1))

end PaperFormalization.Internal

end
