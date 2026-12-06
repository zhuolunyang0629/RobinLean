module

public import PaperFormalization.Internal.Section5MainStatements4
public import PaperFormalization.Internal.Section5MainStatements5
public import PaperFormalization.Internal.Section5MainSetupAux
public import PaperFormalization.Internal.Section5MainSetupSym
public import PaperFormalization.Internal.Section5UHFinalInclusionRep
public import PaperFormalization.Internal.Section5UHBridgePlacement
public import PaperFormalization.Internal.Section5UHBridgeBoundary
public import PaperFormalization.Internal.Section2LinfBound
public import Mathlib.Tactic.FinCases

/-! # Theorems 1.1 / 1.5: the thin-regime local package

`section5_main_thin_setup_of_nodes : l56_package_of_reduction_statement → inclusion_face_datum_statement →
affine_datum_lipschitz_statement → main_thin_setup_statement`.
Route: Lemma 5.6 in package form (`l56_package_of_reduction_statement`) at `Aφ = 1` gives `β, C₆`, the face datum `g`,
the local solution `w`; Lemma 5.5 (general clause, `γ₀ := γ`) gives `vPlus` and `‖DvMinus‖ ≤ C₅/kᵢ ≤ C₅/k₀`;
the Section 2 inclusion-regularity theorem (through `section5_uh_final_inclusion_rep`) gives `vM` continuous on `closure Dᵢ` with `|vM| ≤ 1`,
which equals `vMinus` on `Dᵢ`; the face-datum lemma identifies `g = vM ∘ face` with Lipschitz constant
`L = (1 + M₀ + M₁) C₅/k₀`; the affine-datum lemma bounds the affine coefficients and `gNew`; `V := vPlus − affine` on `W`,
`|V| ≤ 2 + K₁(1 + 2R₀ + M₀ + M₁)`. Symmetric add-on: `section5_setup_sym`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section5_main_thin_setup_of_nodes (hPROJ : l56_package_of_reduction_statement)
    (hDATUM : inclusion_face_datum_statement) (hAFF : affine_datum_lipschitz_statement) :
    main_thin_setup_statement := by
  intro hL56 hL55 hTi n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ
    Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ hγ θ hθ hθ1
  -- constants (all chosen before the configuration); `Exists.elim` keeps the large goal untouched
  have hpk := hPROJ hL56 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ
    Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ hγ
  refine hpk.elim fun β hβ => ?_
  have hpk1 := hβ.2.2 1 zero_le_one
  refine hpk1.elim fun C₆ hC₆ => ?_
  have h55 := (hL55 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ
    Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ hγ).1 γ hγ le_rfl
  refine h55.elim fun β₅ hβ₅ => ?_
  have h55' := hβ₅.2.2
  refine h55'.elim fun C₅ hC₅ => ?_
  have hrep := section5_uh_final_inclusion_rep hTi n hn σ σ hσ le_rfl hσ_lt γ hγ B hB_domain hB_c2σ Ω
    hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz
  refine hrep.elim fun CI hCI => ?_
  have haff := hAFF (n - 1) R₀ μ γ σ θ M hμ hγ hR₀ hθ1.le hM
  refine haff.elim fun CA hCA => ?_
  have hLex : ∃ L : ℝ, L = (1 + M 0 + M 1) * (C₅ / k₀) := ⟨_, rfl⟩
  refine hLex.elim fun L hL => ?_
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact mul_nonneg (add_nonneg (add_nonneg zero_le_one (hM 0)) (hM 1)) (div_nonneg hC₅.1.le hk₀.le)
  have hKex : ∃ K : ℝ, K = 2 + CA * (L + 1) * (1 + 2 * R₀ + M 0 + M 1) := ⟨_, rfl⟩
  refine hKex.elim fun K hK => ?_
  have hKb := section5_setup_K_bounds hCA.1 hL0 hR₀.le (hM 0) (hM 1)
  have hK₁K : CA * (L + 1) ≤ K := hK ▸ hKb.2.1
  have hCAK : CA ≤ K := hKb.2.2.1.trans hK₁K
  have hCALK : CA * L ≤ K := hKb.2.2.2.trans hK₁K
  refine ⟨β, C₆, K, hβ.1, hβ.2.1, hC₆.1.le, hKb.1.trans hK₁K, ?_⟩
  intro Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small hthin a D hplacement hD_lipschitz
    hD_inside hclearance hclearance_one hgap_value U hgap_chart k hk hk_lower SΩ φ f hf hf_c11 u hsol hAφ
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
  -- `L^∞` bounds at `Aφ = 1`
  have hess := section5_ess_sup_le_sup n Ω φ f hf
  have hlinf := section2_linf_bound_of_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ hΩ_domain hD_domain γ hγ k hk φ u hsol
  dsimp only at hlinf
  have hφ1 : eLpNorm (φ : EuclideanSpace ℝ (Fin n) → ℝ) ∞ SΩ ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one, ← hAφ]; exact hess
  -- Lemma 5.5 (general clause at γ)
  have h55c := hC₅.2 Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε a D hplacement hD_lipschitz
    hD_inside hclearance hclearance_one hgap_value hgap_chart k hk hk_lower φ f hf hf_c11 u hsol
  refine h55c.elim fun vPlus h55c => ?_
  refine h55c.elim fun vMinus h55c => ?_
  have hvPc1 := h55c.1
  have hvPae := h55c.2.1
  have hvMinae := h55c.2.2.1
  have hvMinC1 := h55c.2.2.2.1
  have hDmin : ∀ i : Fin 2, Section3.section3SupNorm (D i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vMinus) +
      Section3.section3HolderSeminorm β₅ (D i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vMinus) ≤
        ENNReal.ofReal (C₅ / k i) * Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f :=
    h55c.2.2.2.2.2
  have hvP1 : ∀ x ∈ U, |vPlus x| ≤ 1 :=
    section5_uh_final_abs_le_of_eLpNorm hUopen hvPc1.continuousOn hvPae zero_le_one (hlinf.1.trans hφ1)
  -- the Section 2 inclusion representative
  have hrepc := hCI.2 R₀ Q (fun i => (h i).val) hfaces ε hε a D hplacement hD_lipschitz hD_inside hclearance
    hgap_value γ hγ le_rfl k hk φ f hf hf_c11 u hsol
  refine hrepc.elim fun vM hvM => ?_
  have hvMae := hvM.1
  have hvMcont := hvM.2.1
  have hvMeq : ∀ i, Set.EqOn vM vMinus (D i : Set (EuclideanSpace ℝ (Fin n))) := fun i =>
    section5_setup_eqOn_of_ae (D i).isOpen (hDsub i) hvMae hvMinae ((hvMcont i).mono subset_closure)
      (hvMinC1 i).continuousOn
  have hvMc1 : ∀ i, ContDiffOn ℝ 1 vM (D i : Set (EuclideanSpace ℝ (Fin n))) := fun i =>
    (hvMinC1 i).congr fun x hx => hvMeq i hx
  have hvMsup : ∀ i, Section3.section3SupNorm (D i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vM) ≤
      ENNReal.ofReal (C₅ / k₀) := by
    intro i
    have h1 := hDmin i
    rw [hAφ, mul_one] at h1
    exact section5_setup_supNorm_fderiv_le (D i).isOpen (hvMeq i)
      (h1.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hC₅.1.le hk₀ (hk_lower i))))
  have hvMcl : ∀ i, ∀ x ∈ closure (D i : Set (EuclideanSpace ℝ (Fin n))), |vM x| ≤ 1 := by
    intro i
    refine section5_setup_abs_le_closure (hvMcont i) fun x hx => ?_
    have h1 := hvM.2.2.1 i x hx
    rw [hAφ, ENNReal.toReal_one] at h1
    exact h1
  -- Lemma 5.6 package at `Aφ = 1`
  have hAφ' : Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f = ENNReal.ofReal 1 := by
    rw [hAφ, ENNReal.ofReal_one]
  have hP := hC₆.2 Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε a D hplacement hD_lipschitz
    hD_inside hclearance hclearance_one hgap_value hgap_chart k hk hk_lower φ f hf hf_c11 u hsol hAφ'
  refine hP.elim fun g hP => ?_
  refine hP.elim fun hg hP => ?_
  have hgC := hP.1
  have hgtr := hP.2.1
  have hrest := hP.2.2
  refine hrest.elim fun W hW => ?_
  refine hW.elim fun hb hW => ?_
  refine hW.elim fun hl hW => ?_
  have hWeq := hW.1
  refine hW.2.elim fun w hw => ?_
  have hWU : (W : Set (EuclideanSpace ℝ (Fin n))) ⊆ U := by rw [hWeq]; exact hgap_chart
  -- the face datum
  have hdat := hDATUM n hn σ hσ hσ_lt R₀ c₁ hR₀ hc₁ M hM B hB_bounded hB_c2σ Ω hΩ_bounded hΩ_lipschitz
    Q h c₂ hc₂ hgraphs hnorms hfaces ε hε a D hplacement hD_lipschitz hD_inside hclearance hgap_value
    hgap_chart u vM (C₅ / k₀) (div_nonneg hC₅.1.le hk₀.le) hvMae hvMcont hvMc1 hvMsup g
    (fun i => (hgC i).1.continuousOn) hgtr
  have hgface := hdat.1
  have hgbd : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, |g i t| ≤ 1 := by
    intro i t ht
    rw [hgface i t ht]
    exact hvMcl i _ (frontier_subset_closure
      (hface_fr i (section5_setup_face_mem_graph a Q ε R₀ (fun i => (h i).val) i ht)))
  have hgLip' : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, |g i t - g i t'| ≤ L * ‖t - t'‖ := by
    rw [hL]; exact hdat.2
  -- the affine coefficients
  have haffc := hCA.2 ε L hε hL0 h g hg (fun i => ⟨(hgraphs.1 i).1, (hgraphs.1 i).2.1⟩) hnorms hgbd hgLip'
  dsimp only at haffc
  refine ⟨vPlus, hvPc1, hvPae, W, hb, hl, hWeq, w, _,
    (fun x => vPlus x - ((section5AffineCoefficients ε μ γ hε hμ hγ g hg).1 +
      inner ℝ (section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.1 (Q (x - a)).fst +
      (section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.2 * (Q (x - a)).snd)),
    (section5AffineCoefficients ε μ γ hε hμ hγ g hg).1, (section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.2,
    (section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.1, hw.2.1, ?_, ?_, ?_,
    fun x _ => (sub_add_cancel _ _).symm, haffc.2.2.1.trans hCALK, haffc.2.2.2.1.trans hCAK, haffc.1,
    fun i => (haffc.2.2.2.2.2 i).trans (ENNReal.ofReal_le_ofReal hK₁K),
    fun i t ht t' ht' => (haffc.2.2.2.2.1 i t ht t' ht').trans
      (mul_le_mul_of_nonneg_right hK₁K (norm_nonneg _)), hw.2.2, ?_⟩
  · exact (hvPc1.mono hWU).sub (section5_setup_affine_contDiff a Q _ _ _).contDiffOn
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hWU hvPae, hw.1] with x h1 h2
    rw [h2, ← h1]
  · intro x hx
    have hxU := hWU hx
    rw [hWeq] at hx
    obtain ⟨-, ht, hz1, hz2, -⟩ := hx
    have hh0 := section5_setup_c2_abs_le (h 0) (hM 0) (hnorms 0) _ (mem_ball_zero_iff.2 ht)
    have hh1 := section5_setup_c2_abs_le (h 1) (hM 1) (hnorms 1) _ (mem_ball_zero_iff.2 ht)
    have hz : |(Q (x - a)).snd| ≤ ε / 2 + M 0 + M 1 :=
      section5_setup_z_bound hz1 hz2 hh0 hh1
    have hip : |inner ℝ (section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.1 (Q (x - a)).fst| ≤ CA * L * R₀ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul haffc.2.2.1 ht.le (norm_nonneg _)
        (mul_nonneg hCA.1.le hL0))
    rw [hK]
    exact section5_setup_V_arith (hvP1 x hxU) haffc.2.1 hip haffc.2.2.2.1 hz
      (by linarith only [hε, hε_small, hR₀]) hCA.1.le hL0 hR₀.le (hM 0) (hM 1)
  · intro j
    exact section5_setup_sym hn σ hσ_lt.le B hB_c2σ hR₀ hc₁ hc₂ hε hμ hγ a Q h hgraphs hcontact hfaces
      (fun i => (D i : Set (EuclideanSpace ℝ (Fin n)))) hplacement (fun i => (D i).isOpen) U W hUopen
      hgap_chart hfaceU hWU _ _ vPlus vM hvPc1.continuousOn hvPae hvMcont hvMae g hg hgface j

end PaperFormalization.Internal

end
