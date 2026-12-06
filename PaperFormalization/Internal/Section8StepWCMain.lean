module

public import PaperFormalization.Internal.Section8StatementsTop
public import PaperFormalization.Internal.Section8StepWCPointwiseAe
public import PaperFormalization.Internal.Section8StepWCForcing
public import PaperFormalization.Internal.Section5UHReducedFibre
public import PaperFormalization.Internal.Section5UHReducedPackage
public import PaperFormalization.Internal.Section5UHReducedTransport
public import PaperFormalization.Internal.Section5QuadraticRemainder

/-! # Section 8: crude weighted producer for the variable local problem

`s8_crude_weighted_of_nodes_statement`: the variable reduced equation (`s8_reduced_equation_statement`,
a hypothesis) in place of the constant dimensional reduction in `section5_reduced_data_bounds`.
The extra term is first order and enters the forcing `G` with the weight `(σ' − 1, 1/2)`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff
open PaperFormalization PaperFormalization.Section4 PaperFormalization.Sobolev

namespace PaperFormalization.Internal

theorem section8_crude_weighted_of_nodes : A52.s8_crude_weighted_of_nodes_statement := by
  intro hRED
  unfold A52.s8_crude_weighted_statement
  intro n hn γ₀ Λ μ R σ θ σ' M hμ hR hσ hσ1 hγ₀ hσ'0 hσ'σ hσ'θ hM
  obtain ⟨Aq, hAq, hAqp⟩ := section5_quadratic_remainder_uniform (n - 1) R μ hR hμ σ hσ hσ1 M hM
  obtain ⟨CS0, hCS0, hRED'⟩ := hRED n hn γ₀ Λ hγ₀ M hM
  obtain ⟨Cδ, c5, Nμ, CF, CG, hCδ0, hc50, hCF0, hCG0, hCδd, hc5d, hNd, hCFd, hCGd⟩ :=
    section5_rd_const_exists γ₀ μ R CS0 Aq σ θ σ' M hμ hR hγ₀ hM hAq hCS0
  obtain ⟨cE, hcEd⟩ : ∃ x : ℝ, x = 2 * (|Λ| / γ₀ ^ 2) := ⟨_, rfl⟩
  have hcE : 0 ≤ cE := by rw [hcEd]; positivity
  obtain ⟨CE, hCEd⟩ : ∃ x : ℝ, x = Nμ * cE * R ^ (1 + 0 - 1 - ((σ' : ℝ) - 1)) := ⟨_, rfl⟩
  have hNμ : 0 ≤ Nμ := by rw [hNd]; positivity
  have hCE0 : 0 ≤ CE := by rw [hCEd]; positivity
  refine ⟨CF + (CG + CE) + 1, by positivity, ?_⟩
  intro ε hε c₁ c₂ hc₁ hc₂ h hgeom hnorm hgap a Q W hb hl hW Γ g u V K hK hbond hu hVC hVu hVbd
    hgrad hg
  have hσ'0r : 0 ≤ (σ' : ℝ) := σ'.coe_nonneg
  have hσ'σr : (σ' : ℝ) ≤ (σ : ℝ) := NNReal.coe_le_coe.2 hσ'σ
  have hσ'θr : (σ' : ℝ) ≤ (θ : ℝ) := NNReal.coe_le_coe.2 hσ'θ
  have hσ'1r : (σ' : ℝ) < 1 := hσ'σr.trans_lt (by exact_mod_cast hσ1)
  obtain ⟨W', hb', hl', hW', H⟩ := hRED' R hR σ hσ hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂ h hgeom hnorm a Q
  have hWW : W = W' := TopologicalSpace.Opens.ext (hW.trans hW'.symm)
  subst hWW
  obtain ⟨Y, hY, DV, hVm, hDVm, hDVw, B', hB', b, Db, hbm, hDbm, hbw, F₀, G₁, G₂, hFm, hG₁m,
    hG₂li, hpt, htest⟩ := H Γ g u hbond hu
  have hlow : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, γ₀ ≤ Γ i t :=
    fun i t ht => ((hbond i).1 t ht).1
  have hC1 : ∀ i, ContDiffOn ℝ 1 (Γ i) (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R) :=
    fun i => (hbond i).2.1
  have hder : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      ‖fderiv ℝ (Γ i) t‖ ≤ Λ := fun i => (hbond i).2.2.1
  have hex : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      |(Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹| ≤ cE * ‖t‖ := by
    rw [hcEd]; exact section8_swc_ex_bound R γ₀ Λ hR hγ₀ Γ hlow hC1 hder
  have h0 : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := Metric.mem_ball_self hR
  have hγbar : 0 < 2 / ((Γ 0 0)⁻¹ + (Γ 1 0)⁻¹) :=
    div_pos two_pos (add_pos (inv_pos.2 (lt_of_lt_of_le hγ₀ (hlow 0 0 h0)))
      (inv_pos.2 (lt_of_lt_of_le hγ₀ (hlow 1 0 h0))))
  have hFib := section5_rd_fibre_facts hn hε hR hc₁ hc₂ h hgeom a Q W Y hW' hY u V hVC hVu hVbd
    hgrad DV hDVw
  have hdae := section5_rd_dd_aesm Q R ε DV (by rw [← hY]; exact hDVm.aestronglyMeasurable)
  have hmain := section8_swc_pointwise_ae γ₀ μ R ε c₁ c₂ K Aq Cδ c5 CS0 Nμ CF CG CE cE σ θ σ' M
    hμ hR hε hγ₀ hc₁ hK hM hAq hCδ0 hc50 hCδd hc5d hCS0 hσ'0r hσ'1r hσ'σr hσ'θr h hgeom hnorm
    (fun t ht => (hAqp h hnorm hgap t ht).1) g hg Γ hlow hcE hex b Db F₀ G₁ G₂
    (fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd)
    (fun t z => u.val.fst (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z)))))
    (fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst) (B' : Set _) hB' hNd hCF0 hCG0 hCE0
    hCFd hCGd hCEd
    (hpt.mono fun t ht => by
      obtain ⟨-, -, -, -, hb1, hDb1, -, -, hG21, hFb1, hGb1⟩ := ht
      exact ⟨hb1, hDb1, hG21, hFb1, hGb1⟩)
    (hFib.mono fun t ht htR => (ht htR).mono fun z hz => ⟨hz.2.1, hz.2.2.1, hz.2.2.2⟩)
    hdae
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by linarith)
  have hsub' : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2) ⊆ (B' : Set _) := by
    rw [hB']; exact hsub
  have hbm' : MemLp b 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)) := by
    rw [← hB']; exact hbm
  have hG2li' : LocallyIntegrableOn
      (fun t => G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t)
      (B' : Set (EuclideanSpace ℝ (Fin (n - 1)))) volume := by
    rw [hB'] at hG₂li ⊢
    exact section8_swc_forcing_li R γ₀ cE hγ₀ hcE Γ hlow hC1 hex b G₂ hbm' hG₂li
  have hmono : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2)) ≤
      volume.restrict (B' : Set (EuclideanSpace ℝ (Fin (n - 1)))) :=
    Measure.restrict_mono hsub' le_rfl
  haveI : IsFiniteMeasure
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨w, hwb, hred⟩ := section5_rd_package R ε μ (2 / ((Γ 0 0)⁻¹ + (Γ 1 0)⁻¹)) hR hε hμ hγbar
    B' hB' b Db F₀ G₁ (fun t => G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t)
    hbm hDbm hbw hFm hG₁m hG2li'
    (fun ψ hψ hψc hψs => by
      obtain ⟨h1, h2, h3⟩ := htest ψ hψ hψc hψs
      exact ⟨h1, by simpa only [add_assoc] using h2, by simpa only [add_assoc] using h3⟩)
  have hweights := section5_rd_weighted_of_pointwise R ε μ (σ' : ℝ) ((CF + (CG + CE) + 1) * K) hR
    hμ hε (B' : Set _) hB' F₀ G₁
    (fun t => G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t)
    hFm.aestronglyMeasurable hG₁m.aestronglyMeasurable hG2li'.aestronglyMeasurable
    (hmain.mono fun t ht htR ht0 => (ht htR).2 ht0)
  have hG2m : MemLp
      (fun t => G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2))) := by
    refine MemLp.of_bound ((hG2li'.mono_set hsub').aestronglyMeasurable)
      (c5 * K * R ^ (θ : ℝ) + cE * R * K) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hmain,
      ae_restrict_mem (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin (n - 1))))
        (ε := R / 2))] with t ht htm
    have ht' : ‖t‖ < R / 2 := by simpa using htm
    rw [Real.norm_eq_abs]
    exact (ht ht').1
  have hXeq : ∀ (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ),
      section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))) =
        a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + (h 1).val t +
          (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε))) := by
    intro t z
    rw [← section4FlatteningMap_eq_anchorX]
    simp [section4FlatteningMap, section4FlatteningDelta, mul_div_assoc]
  unfold A52.s8WeightedInput
  intro Bh
  refine ⟨hγbar, w, fun t => μ⁻¹ • F₀ t,
    fun t => μ⁻¹ * (G₁ t + (G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t)),
    ?_, hred, (hFm.mono_measure hmono).const_smul μ⁻¹,
    ((hG₁m.mono_measure hmono).add hG2m).const_mul μ⁻¹, hweights.1, hweights.2⟩
  have hform := section5_rd_w_formula R ε b _
    (fun t z => u.val.fst (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))))) V
    (fun t z => a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + (h 1).val t +
      (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε))))
    hwb
    ((ae_restrict_of_ae_restrict_of_subset hsub' hpt).mono fun t ht => ht.2.2.2.2.1)
    ((ae_restrict_of_ae_restrict_of_subset hsub hFib).mono fun t ht htR =>
      (ht htR).mono fun z hz => hz.1.trans (congrArg V (hXeq t z)))
  filter_upwards [hform] with t ht
  rw [ht]
  exact (sub_zero _).symm

end PaperFormalization.Internal
