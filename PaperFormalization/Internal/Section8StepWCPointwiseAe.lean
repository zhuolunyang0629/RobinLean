module

public import PaperFormalization.Internal.Section8StepWCPointwise

/-! # Crude weighted producer (variable `Γ`): a.e. pointwise weighted bounds

Variable analogue of `section5_rd_pointwise_ae`: `G₂` carries `Γᵢ(t)⁻¹`, and the first-order term
`ex(t) · b(t)` with `ex = Γ₀(t)⁻¹ − Γ₀(0)⁻¹ + Γ₁(t)⁻¹ − Γ₁(0)⁻¹` is added to the forcing. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff
open PaperFormalization PaperFormalization.Section4 PaperFormalization.Sobolev

namespace PaperFormalization.Internal

theorem section8_swc_pointwise_ae {n : ℕ}
    (γ₀ μ R ε c₁ c₂ K Aq Cδ c5 CS0 Nμ CF CG CE cE : ℝ) (σ θ σ' : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hε : 0 < ε) (hγ₀ : 0 < γ₀) (hc₁ : 0 < c₁)
    (hK : 0 ≤ K) (hM : ∀ i, 0 ≤ M i) (hAq : 0 < Aq) (hCδ : 0 < Cδ) (hc5 : 0 ≤ c5)
    (hCδd : Cδ = 1 + μ + Aq * R ^ (σ : ℝ)) (hc5d : c5 = γ₀⁻¹ * ((1 + M 0) + (1 + M 1)))
    (hCS0 : 0 < CS0)
    (hσ'0r : 0 ≤ (σ' : ℝ)) (hσ'1r : (σ' : ℝ) < 1) (hσ'σr : (σ' : ℝ) ≤ (σ : ℝ))
    (hσ'θr : (σ' : ℝ) ≤ (θ : ℝ))
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (hnorm : ∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (he : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      |(h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2| ≤ Aq * ‖t‖ ^ (2 + (σ : ℝ)))
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hg : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      |g i t| ≤ K * ‖t‖ ^ (θ : ℝ))
    (Γ : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hΓ : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, γ₀ ≤ Γ i t)
    (hcE : 0 ≤ cE)
    (hex : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      |(Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹| ≤ cE * ‖t‖)
    (b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (Db F₀ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (G₁ G₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (dd vv : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ)
    (pp : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin (n - 1)))
    (S : Set (EuclideanSpace ℝ (Fin (n - 1)))) (hS : S = Metric.ball 0 R)
    (hNd : Nμ = Real.sqrt (max μ 1) / μ) (hCF0 : 0 ≤ CF) (hCG0 : 0 ≤ CG) (hCE0 : 0 ≤ CE)
    (hCFd : CF = Nμ * ((CS0 * Cδ / 2) * R ^ (1 + 1 - 1 - (σ' : ℝ)) +
      (CS0 * Aq * (1 + M 0 + 2 * M 1)) * R ^ (2 + (σ : ℝ) + -1 - 1 - (σ' : ℝ))))
    (hCGd : CG = Nμ * ((CS0 * Cδ / 2) * R ^ (0 + 1 - 1 - ((σ' : ℝ) - 1)) +
      CS0 * R ^ (2 + 0 - 1 - ((σ' : ℝ) - 1)) + c5 * R ^ ((θ : ℝ) + 0 - 1 - ((σ' : ℝ) - 1))))
    (hCEd : CE = Nμ * cE * R ^ (1 + 0 - 1 - ((σ' : ℝ) - 1)))
    (hpt : ∀ᵐ t ∂(volume.restrict S),
      b t = (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, vv t z ∧
      Db t = (2 * ε)⁻¹ • ∫ z in Set.Ioo (-ε) ε, pp t z ∧
      G₂ t = -(Γ 0 t)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h 0).val t‖ ^ 2) * g 0 t -
        (Γ 1 t)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h 1).val t‖ ^ 2) * g 1 t ∧
      ENNReal.ofReal ‖F₀ t‖ ≤ ENNReal.ofReal CS0 *
        (ENNReal.ofReal (ε * ‖t‖) * ENNReal.ofReal ((2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, |dd t z|) +
          ENNReal.ofReal |(h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2| * ENNReal.ofReal ‖Db t‖) ∧
      ENNReal.ofReal |G₁ t| ≤ ENNReal.ofReal CS0 *
        (ENNReal.ofReal ε * eLpNorm (dd t) ∞ (volume.restrict (Set.Ioo (-ε) ε)) +
          ENNReal.ofReal (‖t‖ ^ 2 * |b t|)))
    (hFib : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)),
      ‖t‖ < R / 2 → ∀ᵐ z ∂(volume.restrict (Set.Ioo (-ε) ε)),
        |vv t z| ≤ K ∧
        |dd t z| ≤ (|ε + (h 0).val t - (h 1).val t| / (2 * ε)) *
          (K * (ε + ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ))) ∧
        ‖pp t z‖ ≤ (1 + ‖fderiv ℝ (h 0).val t‖ + 2 * ‖fderiv ℝ (h 1).val t‖) *
          (K * (ε + ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ))))
    (hdae : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)),
      AEStronglyMeasurable (dd t) (volume.restrict (Set.Ioo (-ε) ε))) :
    ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)),
      ‖t‖ < R / 2 →
      |G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t| ≤
        c5 * K * R ^ (θ : ℝ) + cE * R * K ∧
      (t ≠ 0 →
      ‖μ⁻¹ • F₀ t‖ / (‖t‖ ^ (σ' : ℝ) * (ε / μ + ‖t‖ ^ 2) ^ (1 - 1 / 2 : ℝ)) ≤
        (CF + (CG + CE) + 1) * K ∧
      ‖μ⁻¹ * (G₁ t + (G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t))‖ /
        (‖t‖ ^ ((σ' : ℝ) - 1) * (ε / μ + ‖t‖ ^ 2) ^ (1 - 1 / 2 : ℝ)) ≤
        (CF + (CG + CE) + 1) * K) := by
  subst hS
  filter_upwards [hpt, hFib, hdae,
    ae_restrict_mem (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin (n - 1)))) (ε := R))]
    with t hp hf hdt htB htR
  obtain ⟨hbt, hDbt, hG2t, hFb, hGb⟩ := hp
  have htR' : ‖t‖ < R := by rw [mem_ball_zero_iff] at htB; exact htB
  have hf' := hf htR
  have hjet : ∀ i, (h i).val 0 = 0 ∧
      HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) 0 :=
    fun i => ⟨(hgeom.1 i).1, (hgeom.1 i).2.1⟩
  have hder : ∀ i, ‖fderiv ℝ (h i).val t‖ ≤ M i := fun i =>
    (section4_c2_graph_deriv_norm_bounds σ (h i) (M i) (hM i) (hnorm i) (hjet i).2 htB).2
  have hG2 : |G₂ t| ≤ c5 * K * ‖t‖ ^ (θ : ℝ) := by
    rw [hG2t, hc5d]
    refine section8_swc_G2_bound γ₀ _ _ (M 0) (M 1) K (‖t‖ ^ (θ : ℝ)) _ _ _ _ hγ₀
      (hΓ 0 t htB) (hΓ 1 t htB)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_ ?_ (hg 0 t htB) (hg 1 t htB) hK
      (Real.rpow_nonneg (norm_nonneg _) _) (hM 0) (hM 1)
    · exact section5_rd_sqrt_le_one_add _ _ (norm_nonneg _) (hder 0)
    · exact section5_rd_sqrt_le_one_add _ _ (norm_nonneg _) (hder 1)
  have hb_le : |b t| ≤ K := by
    have hv : ∀ᵐ z ∂(volume.restrict (Set.Ioo (-ε) ε)), |vv t z| ≤ K := by
      filter_upwards [hf'] with z hz using hz.1
    have := section5_rd_avg_le (V := ℝ) hε (vv t) hv
    rw [hbt]; simpa [smul_eq_mul, Real.norm_eq_abs] using this
  have hE : |((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t| ≤ cE * ‖t‖ * K := by
    rw [abs_mul]
    exact mul_le_mul (hex t htB) hb_le (abs_nonneg _) (by positivity)
  refine ⟨?_, fun ht0 => ?_⟩
  · have h1 : ‖t‖ ^ (θ : ℝ) ≤ R ^ (θ : ℝ) := Real.rpow_le_rpow (norm_nonneg _) htR'.le θ.coe_nonneg
    calc |G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t|
        ≤ |G₂ t| + |((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t| := abs_add_le _ _
      _ ≤ c5 * K * R ^ (θ : ℝ) + cE * R * K := by
        have h2 : c5 * K * ‖t‖ ^ (θ : ℝ) ≤ c5 * K * R ^ (θ : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : cE * ‖t‖ * K ≤ cE * R * K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htR'.le hcE) hK
        linarith
  · have hr0 : 0 < ‖t‖ := norm_pos_iff.2 ht0
    have hgap0 : c₁ * ‖t‖ ^ 2 ≤ (h 0).val t - (h 1).val t := hgeom.2.1 t htB
    have hδ0 : 0 ≤ ε + (h 0).val t - (h 1).val t := by
      have := mul_nonneg hc₁.le (sq_nonneg ‖t‖)
      linarith
    have he1 := he t htB
    have hs2 : ((ε + ‖t‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 = ε + ‖t‖ ^ 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    have hrσ : ‖t‖ ^ (2 + (σ : ℝ)) ≤ ‖t‖ ^ 2 * R ^ (σ : ℝ) := by
      rw [Real.rpow_add hr0, Real.rpow_two]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hr0.le htR'.le σ.coe_nonneg) (sq_nonneg _)
    have hδρ : ε + (h 0).val t - (h 1).val t ≤ Cδ * ((ε + ‖t‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [hs2]
      have h1 := (abs_le.1 he1).2
      exact section5_rd_delta_bound ε μ ‖t‖ _ Aq (R ^ (σ : ℝ)) Cδ _ hε hμ hAq
        (Real.rpow_nonneg hR.le _) (by ring) (h1.trans (mul_le_mul_of_nonneg_left hrσ hAq.le)) hCδd
    have hKρ : 0 ≤ K * (ε + ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg hK (Real.rpow_nonneg (by positivity) _)
    have key := section5_rd_pointwise_final ε μ R (σ : ℝ) (σ' : ℝ) (θ : ℝ) K CS0 CS0 Aq Cδ
      (1 + M 0 + 2 * M 1) c5 t (dd t) (vv t) (pp t) (F₀ t) (Db t) (G₁ t) (G₂ t)
      ((h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2) (ε + (h 0).val t - (h 1).val t) (b t) hμ hε hr0 htR'
      hK hCS0.le le_rfl hAq.le hCδ.le (by linarith [hM 0, hM 1]) hc5 hσ'0r hσ'1r hσ'σr hσ'θr hδ0 hδρ
      he1 hdt
      (by
        filter_upwards [hf'] with z hz
        have := hz.2.1
        rwa [abs_of_nonneg hδ0] at this)
      (by
        filter_upwards [hf'] with z hz
        refine hz.2.2.trans (mul_le_mul_of_nonneg_right ?_ hKρ)
        have := hder 0
        have := hder 1
        have := hM 0
        have := hM 1
        linarith)
      (by filter_upwards [hf'] with z hz using hz.1)
      hbt hDbt hFb hGb hG2
    obtain ⟨k1, k2⟩ := key
    rw [← hNd] at k1 k2
    -- the first-order term, weighted at `(σ' - 1, 1/2)`
    have wE := section5_rd_weight_le μ ε R ‖t‖ ((σ' : ℝ) - 1) 1 0 (cE * K)
      |((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t| hμ hε hr0 htR' (by norm_num)
      (by linarith) (by positivity)
      (by
        rw [Real.rpow_one, Real.rpow_zero, mul_one]
        linarith [hE])
    rw [← hNd] at wE
    have hden : 0 < ‖t‖ ^ ((σ' : ℝ) - 1) * (ε / μ + ‖t‖ ^ 2) ^ (1 - 1 / 2 : ℝ) := by positivity
    constructor
    · refine k1.trans ?_
      have : K * Nμ * ((CS0 * Cδ / 2) * R ^ (1 + 1 - 1 - (σ' : ℝ)) +
          (CS0 * Aq * (1 + M 0 + 2 * M 1)) * R ^ (2 + (σ : ℝ) + -1 - 1 - (σ' : ℝ))) = K * CF := by
        rw [hCFd]; ring
      rw [this]
      have := section5_rd_mul_le K CF (CG + CE) hK hCF0 (by positivity)
      exact this
    · have e3 : ‖μ⁻¹ * (G₁ t + (G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t))‖ ≤
          ‖μ⁻¹ * (G₁ t + G₂ t)‖ +
            |((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t| / μ := by
        have e4 : μ⁻¹ * (G₁ t + (G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t)) =
            μ⁻¹ * (G₁ t + G₂ t) +
              μ⁻¹ * (((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t) := by ring
        rw [e4]
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        congr 1
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hμ), inv_mul_eq_div]
      calc _ ≤ (‖μ⁻¹ * (G₁ t + G₂ t)‖ +
            |((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t| / μ) /
            (‖t‖ ^ ((σ' : ℝ) - 1) * (ε / μ + ‖t‖ ^ 2) ^ (1 - 1 / 2 : ℝ)) :=
            div_le_div_of_nonneg_right e3 hden.le
        _ = ‖μ⁻¹ * (G₁ t + G₂ t)‖ / (‖t‖ ^ ((σ' : ℝ) - 1) * (ε / μ + ‖t‖ ^ 2) ^ (1 - 1 / 2 : ℝ)) +
            |((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t| / μ /
            (‖t‖ ^ ((σ' : ℝ) - 1) * (ε / μ + ‖t‖ ^ 2) ^ (1 - 1 / 2 : ℝ)) := add_div _ _ _
        _ ≤ K * CG + K * CE := by
          refine add_le_add ?_ ?_
          · refine k2.trans (le_of_eq ?_)
            rw [hCGd]; ring
          · refine wE.trans (le_of_eq ?_)
            rw [hCEd]; ring
        _ = K * (CG + CE) := by ring
        _ ≤ (CF + (CG + CE) + 1) * K := section5_rd_mul_le' K CF (CG + CE) hK hCF0 (by positivity)

end PaperFormalization.Internal
