module

public import PaperFormalization.Internal.Section8StatementsTop
public import PaperFormalization.Internal.Section8SetupStatements
public import PaperFormalization.Internal.Section8SetupAux
public import PaperFormalization.Internal.Section5L56Assembly
public import PaperFormalization.Internal.Section5MainSetupAux
public import PaperFormalization.Internal.Section5UHFinalInclusionRep
public import PaperFormalization.Internal.Section5UHBridgePlacement
public import PaperFormalization.Internal.Section5UHBridgeBoundary
public import Mathlib.Tactic.FinCases

/-! # Section 8 thin-regime setup: the composition

`section8_thin_setup_of_parts`: coefficient cancellation → datum bounds → forcing bounds → package → symmetric add-on →
`A52.s8_thin_setup_of_nodes_statement` (pattern `section5_main_thin_setup_of_nodes`). Constants (before the configuration): `Λ` from the
bonding statement, `β, C₅` from the variable Lemma 5.5, `Λ_G` from the face-datum statement `section5_l56_face_data` (γ-free),
`C_R` from the package (via the variable reduced equation), `C_A` from the datum bounds,
`C_F` from the forcing bounds at `K₂ = 1 + Λ_G C₅`; `C₆ = C_R + C_F`, `L = Λ_G (C₅/k₀)`,
`K = Λ + 2 + C_A (L + 2)(1 + 2R₀ + M₀ + M₁)`. Per configuration: bonding (Γ class, `Γᵢ(0) = gᵢ(0)`, continuity of γ),
the `L∞` bound (`|u±| ≤ 1`), the variable Lemma 5.5 (`vPlus`, `vMinus` with the inclusion bound), the inclusion Hölder estimate
(representative `vM`), the face datum `g = vM ∘ face` (`C^{1,β}`), the gap chart `W` of the package, global-to-local (local
solution with datum `g`), the affine bridge with the Γ-weighted coefficients (coefficient cancellation: `gNew(0) = 0`), the datum
bounds, the forcing bounds (`G₂` bounds), the package, and the symmetric add-on. The datum transfer is not used. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5 PaperFormalization.Section8
open PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

theorem section8_thin_setup_of_parts (hV1 : s8_affine_coefficients_statement)
    (hV1b : s8_affine_datum_bounds_statement) (hV2 : s8_affine_forcing_bounds_statement)
    (hV3 : s8_reduced_package_of_nodes_statement) (hV4 : s8_setup_sym_statement) :
    s8_thin_setup_of_nodes_statement := by
  intro hL55 hTINS hRED _hDT hAFFV hLOC hBOND hLINF hP51 hD27 hG811 hG836 hDL hEM n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ
    hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ gR hg_lower
    hg_c11 γbar θ hθ hθ1
  -- constants
  refine (hBOND n hn σ hσ hσ_lt R₀ c₁ hR₀ hc₁ M hM B hB_bounded γ₀ hγ₀ gR hg_lower hg_c11).elim
    fun Λ HB => ?_
  have hΛ := HB.1; have hBONDc := HB.2; clear HB
  have h55 := hL55 hP51 hD27 hG811 hG836 hDL hEM n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded
    hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ gR hg_lower hg_c11
  dsimp only at h55
  refine h55.elim fun β H55 => ?_
  have hβ := H55.1; have hβσ := H55.2.1
  refine H55.2.2.elim fun C₅ H55' => ?_
  have hC₅ := H55'.1; have hL55c := H55'.2; clear h55 H55 H55'
  have hti := hTINS hDL hEM n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ
    Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ gR hg_lower hg_c11
  dsimp only at hti
  refine hti.elim fun βI HTI => ?_
  refine HTI.2.2.elim fun CI HTI' => ?_
  have hTIc := HTI'.2; clear hti HTI HTI'
  refine (section5_l56_face_data n σ β R₀ M hR₀ hβ hβσ hσ_lt hM).elim fun ΛG HG => ?_
  have hΛG := HG.1; have hGc := HG.2; clear HG
  refine (hV3 hRED n hn γ₀ Λ hγ₀ M hM).elim fun CR HR => ?_
  have hCR := HR.1; have hV3c := HR.2; clear HR
  refine (hV1b (n - 1) R₀ μ γ₀ Λ γbar σ θ M hμ hγ₀ hR₀ hθ1.le hM).elim fun CA HA => ?_
  have hCA := HA.1; have hV1bc := HA.2; clear HA
  have hΛC : 0 ≤ ΛG * C₅ := mul_nonneg hΛG hC₅.le
  have hK₂ : 0 ≤ 1 + ΛG * C₅ := by linarith
  refine (hV2 (n - 1) R₀ μ γ₀ Λ γbar k₀ (1 + ΛG * C₅) hR₀ hμ σ β hσ hσ_lt hγ₀ hβ hβσ hk₀
    hK₂ M hM).elim fun CF HF => ?_
  have hCF := HF.1; have hV2c := HF.2; clear HF
  refine (⟨_, rfl⟩ : ∃ L : ℝ, L = ΛG * (C₅ / k₀)).elim fun L hL => ?_
  have hL0 : 0 ≤ L := by rw [hL]; exact mul_nonneg hΛG (div_nonneg hC₅.le hk₀.le)
  refine (⟨_, rfl⟩ : ∃ K₀ : ℝ, K₀ = 2 + CA * (L + 1 + 1) * (1 + 2 * R₀ + M 0 + M 1)).elim fun K₀ hK₀ => ?_
  have hKb := section5_setup_K_bounds hCA (by linarith : 0 ≤ L + 1) hR₀.le (hM 0) (hM 1)
  have hK₁ : CA * (L + 1 + 1) ≤ K₀ := hK₀ ▸ hKb.2.1
  have hK₀0 : 0 ≤ K₀ := hKb.1.trans hK₁
  have hCAK : CA ≤ K₀ := hKb.2.2.1.trans hK₁
  have hCALK : CA * (L + 1) ≤ K₀ := hKb.2.2.2.trans hK₁
  clear hBOND hL55 hTINS hV1b hV2 hV3
  refine ⟨β, CR + CF, Λ + K₀, hβ, hβσ, (add_pos hCR hCF).le, add_nonneg hΛ.le hK₀0, ?_⟩
  intro Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small hthin a D hplacement hD_lipschitz
    hD_inside hclearance hclearance_one hgap_value U hgap_chart k hk hk_lower γ hγ_ref hγ SΩ φ f hf hf_c11 u
    hsol hAφ
  -- geometry
  have hpl := section5_placement_transport n R₀ ε a Q (fun i => (h i).val) B D hB_domain hfaces hplacement
  have hD_domain := hpl.1
  have hface_fr := hpl.2.1
  have hDsub : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1 :=
    fun i => section5_setup_D_sub (fun i => (D i : Set (EuclideanSpace ℝ (Fin n)))) i
  have hUopen : IsOpen U := Ω.isOpen.sdiff isClosed_closure
  have hfaceU : ∀ i, Section3.section3Graph a Q ε R₀ (fun i => (h i).val) i ∩ U = ∅ := by
    intro i
    refine Set.eq_empty_of_subset_empty fun x hx => ?_
    exact hx.2.2 (closure_mono (hDsub i) (frontier_subset_closure (hface_fr i hx.1)))
  -- bonding
  have HB := hBONDc Q h c₂ hc₂ hgraphs hnorms hfaces ε hε a D hplacement γ hγ_ref
  have hΓb := HB.1; have hΓ0 := HB.2.1; have hγc := HB.2.2.2.1; clear HB
  have hΓpos : ∀ i, γ₀ ≤ s8FacePull n a Q ε (fun i => (h i).val) γ i 0 := fun i =>
    ((hΓb i).1 0 (Metric.mem_ball_self hR₀)).1
  have hγbarΓ : γbar = 2 / ((s8FacePull n a Q ε (fun i => (h i).val) γ 0 0)⁻¹ +
      (s8FacePull n a Q ε (fun i => (h i).val) γ 1 0)⁻¹) := by
    show 2 / ((gR 0 0)⁻¹ + (gR 1 0)⁻¹) = _
    rw [hΓ0 0, hΓ0 1]
  have hγbar0 : 0 < γbar := by
    rw [hγbarΓ]
    exact div_pos two_pos (add_pos (inv_pos.2 (hγ₀.trans_le (hΓpos 0))) (inv_pos.2 (hγ₀.trans_le (hΓpos 1))))
  -- `L∞` bound at `Aφ = 1`
  have hess := section5_ess_sup_le_sup n Ω φ f hf
  have hlinf := hLINF n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance ⟨ε, hε, hgap_value⟩
    hΩ_domain hD_domain γ hγ k hk φ u hγc hsol
  dsimp only at hlinf
  have hφ1 : eLpNorm (φ : EuclideanSpace ℝ (Fin n) → ℝ) ∞ SΩ ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one, ← hAφ]; exact hess
  -- variable Lemma 5.5
  refine (hL55c Q h c₂ hc₂ hgraphs hnorms hquadratic
    hcontact hfaces ε hε hε_small a D hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value
    hgap_chart k hk hk_lower γ hγ_ref hγ φ f hf hf_c11 u hsol).elim fun vPlus H5 => ?_
  refine H5.elim fun vMinus H5' => ?_
  have hvPc1 := H5'.1; have hvPae := H5'.2.1; have hvMinae := H5'.2.2.1; have hvMinC1 := H5'.2.2.2.1
  have h55r := H5'.2.2.2.2; clear H5 H5'
  have hDmin : ∀ i : Fin 2, Section3.section3SupNorm (D i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vMinus) +
      Section3.section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vMinus) ≤
        ENNReal.ofReal (C₅ / k i) := by
    intro i
    have h1 := h55r.2 i
    rw [hAφ, mul_one] at h1
    exact h1
  have hvP1 : ∀ x ∈ U, |vPlus x| ≤ 1 :=
    section5_uh_final_abs_le_of_eLpNorm hUopen hvPc1.continuousOn hvPae zero_le_one (hlinf.1.trans hφ1)
  -- inclusion Hölder representative
  refine (hTIc Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small a D
    hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk hk_lower γ hγ_ref hγ
    φ f hf hf_c11 u hsol).elim fun vM HT => ?_
  have hvMae := HT.1; have hvMc := HT.2; clear HT
  have hvMcont : ∀ i, ContinuousOn vM (closure (D i : Set (EuclideanSpace ℝ (Fin n)))) := fun i => (hvMc i).1
  have hvMDi : ∀ i, ∀ x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))), |vM x| ≤ 1 := fun i =>
    section5_uh_final_abs_le_of_eLpNorm (D i).isOpen ((hvMcont i).mono subset_closure)
      (ae_restrict_of_ae_restrict_of_subset (hDsub i) hvMae) zero_le_one
      ((eLpNorm_mono_measure _ (Measure.restrict_mono (hDsub i) le_rfl)).trans (hlinf.2.trans hφ1))
  have hvMcl : ∀ i, ∀ x ∈ closure (D i : Set (EuclideanSpace ℝ (Fin n))), |vM x| ≤ 1 := fun i =>
    section5_setup_abs_le_closure (hvMcont i) (hvMDi i)
  -- the face datum
  have HG := hGc B hB_domain hB_c2σ Q h hnorms hfaces ε hε a D hplacement vMinus vM
    (fun i => C₅ / k i) 1 (fun i => div_nonneg hC₅.le (hk i).le) hvMinC1 hDmin hvMcont
    (hvMae.trans hvMinae.symm) hvMDi
  have hgC1 := HG.1; have hgd := HG.2.1; have hgder := HG.2.2.2.2.2; clear HG; clear hL55c hTIc hBONDc
  let gd : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t =>
    vM (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))
  have hgbd : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, |gd i t| ≤ 1 := fun i t ht =>
    hvMcl i _ (frontier_subset_closure
      (hface_fr i (section5_setup_face_mem_graph a Q ε R₀ (fun i => (h i).val) i ht)))
  have hgderk : ∀ i, Section3.section3SupNorm (Metric.ball 0 R₀) (fderiv ℝ (gd i)) +
      Section3.section3HolderSeminorm β (Metric.ball 0 R₀) (fderiv ℝ (gd i)) ≤ ENNReal.ofReal L := fun i =>
    (hgder i).trans (ENNReal.ofReal_le_ofReal (hL ▸ mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hC₅.le hk₀ (hk_lower i)) hΛG))
  have hgLip : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, |gd i t - gd i t'| ≤ L * ‖t - t'‖ :=
    fun i => section8_setup_lip_of_supNorm (hgC1 i) hL0 (hgderk i)
  have hh0 : ∀ i, (h i).val 0 = 0 ∧ HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) 0 :=
    fun i => ⟨(hgraphs.1 i).1, (hgraphs.1 i).2.1⟩
  -- the gap chart of the package, global-to-local
  refine (hV3c R₀ hR₀ σ hσ hσ_lt ε hε μ c₁ c₂ hμ hc₁ hc₂ h hgraphs hnorms a Q).elim fun W HW => ?_
  refine HW.elim fun hb HW' => ?_
  refine HW'.elim fun hl HW'' => ?_
  have hWeq := HW''.1; have hV3w := HW''.2; clear HW HW' HW''
  have hWU : (W : Set (EuclideanSpace ℝ (Fin n))) ⊆ U := by rw [hWeq]; exact hgap_chart
  refine (hLOC n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
    ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u hγc hsol ε R₀ a Q (fun i => (h i).val) hε hR₀
    (fun i => (h i).property.continuousOn) hgap_chart hface_fr W hb hl hWeq vM hvMcont hvMae).elim
    fun w₀ HL => ?_
  have hw₀ae := HL.1; have hw₀loc := HL.2; clear HL; clear hV3c hLOC
  -- affine bridge with the Γ-weighted coefficients
  let Γ := s8FacePull n a Q ε (fun i => (h i).val) γ
  let cf := s8AffineCoeff ε μ γbar Γ gd
  have hγbarΓ' : γbar = 2 / ((Γ 0 0)⁻¹ + (Γ 1 0)⁻¹) := hγbarΓ
  refine (hAFFV n hn ε R₀ c₁ c₂ γ₀ Λ hε hγ₀ hR₀ hc₁ hc₂ h hgraphs a Q W hb hl
    hWeq Γ gd w₀ hΓb hw₀loc cf.1 cf.2.2 cf.2.1).elim fun w HA => ?_
  refine HA.elim fun gNew HA' => ?_
  have hwae := HA'.1; have hgNew := HA'.2.1; have hwloc := HA'.2.2; clear HA HA'
  have hgNew' : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      gNew i t = s8AffineDatum ε cf.1 cf.2.2 cf.2.1 Γ gd (fun i => (h i).val) i t := hgNew
  -- coefficients, datum bounds, forcing bounds
  have hz := (hV1 (n - 1) ε μ γbar Γ gd (fun i => (h i).val) hε hγbar0 (hγ₀.trans_le (hΓpos 0))
    (hγ₀.trans_le (hΓpos 1)) hh0).1
  have HV := hV1bc ε L hε hL0 h Γ gd hΓb hγbarΓ' hgd hh0 hnorms hgbd hgLip
  have hA1 := HV.1; have hbT := HV.2.1; have hbN := HV.2.2.1; have hgNLip := HV.2.2.2.1; have hgNHol := HV.2.2.2.2
  clear HV
  have hF := hV2c ε hε h Γ gd k hk_lower hΓb hγbarΓ' hh0 hnorms hquadratic hgC1
    (fun i => (hgbd i 0 (Metric.mem_ball_self hR₀)).trans (by linarith))
    (fun i => (hgder i).trans (ENNReal.ofReal_le_ofReal (section8_setup_amp_le (hk i))))
  have hkk : 0 ≤ 1 / k 0 + 1 / k 1 + |cf.2.2| :=
    add_nonneg (add_nonneg (one_div_pos.2 (hk 0)).le (one_div_pos.2 (hk 1)).le) (abs_nonneg _)
  have hG2 : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      (μ * (2 / ((Γ 0 0)⁻¹ + (Γ 1 0)⁻¹)) ≠ 1 →
        |-(Γ 0 t)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h 0).val t‖ ^ 2) * gNew 0 t -
          (Γ 1 t)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h 1).val t‖ ^ 2) * gNew 1 t| ≤
          (CR + CF) * ‖t‖ ^ (1 + (β : ℝ))) ∧
      (μ * (2 / ((Γ 0 0)⁻¹ + (Γ 1 0)⁻¹)) = 1 →
        |-(Γ 0 t)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h 0).val t‖ ^ 2) * gNew 0 t -
          (Γ 1 t)⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h 1).val t‖ ^ 2) * gNew 1 t| ≤
          (CR + CF) * (1 / k 0 + 1 / k 1 + |cf.2.2|) * ‖t‖) := by
    intro t ht
    rw [hgNew' 0 t ht, hgNew' 1 t ht, ← hγbarΓ']
    obtain ⟨h1, h2⟩ := hF t ht
    refine ⟨fun hne => (h1 hne).trans ?_, fun heq => (h2 heq).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg t) _)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hkk) (norm_nonneg t)
  -- the package
  have hpkg := hV3w Γ gNew w hΓb hwloc β (CR + CF) ((CR + CF) * (1 / k 0 + 1 / k 1 + |cf.2.2|))
    (by linarith) hG2
  rw [← hγbarΓ'] at hpkg
  refine ⟨vPlus, hvPc1, hvPae, W, hb, hl, hWeq, w, gNew,
    (fun x => vPlus x - (cf.1 + inner ℝ cf.2.1 (Q (x - a)).fst + cf.2.2 * (Q (x - a)).snd)),
    cf.1, cf.2.2, cf.2.1, hwloc, section8_face_bonding_mono (by linarith) hΓb, ?_, ?_, ?_,
    fun x _ => (sub_add_cancel _ _).symm, hbT.trans (by linarith), hbN.trans (by linarith),
    fun i => (hgNew i 0 (Metric.mem_ball_self hR₀)).trans (hz i), ?_, ?_, hpkg, ?_⟩
  · exact (hvPc1.mono hWU).sub (section5_setup_affine_contDiff a Q _ _ _).contDiffOn
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hWU hvPae, hw₀ae, hwae] with x h1 h2 h3
    rw [h3, h2, ← h1]
  · intro x hx
    have hxU := hWU hx
    rw [hWeq] at hx
    obtain ⟨-, ht, hz1, hz2, -⟩ := hx
    have hh0' := section5_setup_c2_abs_le (h 0) (hM 0) (hnorms 0) _ (mem_ball_zero_iff.2 ht)
    have hh1' := section5_setup_c2_abs_le (h 1) (hM 1) (hnorms 1) _ (mem_ball_zero_iff.2 ht)
    have hzb : |(Q (x - a)).snd| ≤ ε / 2 + M 0 + M 1 := section5_setup_z_bound hz1 hz2 hh0' hh1'
    have hip : |inner ℝ cf.2.1 (Q (x - a)).fst| ≤ CA * (L + 1) * R₀ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hbT ht.le (norm_nonneg _)
        (mul_nonneg hCA.le (by linarith)))
    have hV := section5_setup_V_arith (hvP1 x hxU) hA1 hip hbN hzb (by linarith only [hε, hε_small, hR₀])
      hCA.le (by linarith : 0 ≤ L + 1) hR₀.le (hM 0) (hM 1)
    rw [← hK₀] at hV
    exact hV.trans (by linarith)
  · intro i
    rw [section8_setup_holderNorm_congr θ (fun t ht => hgNew' i t ht)]
    exact (hgNHol i).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · intro i t ht t' ht'
    rw [hgNew' i t ht, hgNew' i t' ht']
    exact (hgNLip i t ht t' ht').trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · intro j refl hUinv hPodd hModd _hγeven
    obtain ⟨heven, hA0, hbN0, hVodd⟩ := hV4 n hn σ hσ_lt.le B hB_c2σ R₀ c₁ c₂ ε μ γbar hR₀ hc₁ hc₂ hε a Q h
      hgraphs hcontact hfaces (fun i => (D i : Set (EuclideanSpace ℝ (Fin n)))) hplacement
      (fun i => (D i).isOpen) U W hUopen hgap_chart hfaceU hWU _ _ vPlus vM hvPc1.continuousOn hvPae hvMcont
      hvMae Γ gd hgd (fun i t _ => rfl) j hUinv hPodd hModd
    exact ⟨hA0, hbN0, heven, hVodd⟩

end PaperFormalization.Internal

end
