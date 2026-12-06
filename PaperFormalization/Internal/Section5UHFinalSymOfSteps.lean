module

public import PaperFormalization.Internal.Section5UHFinalSymThinStep
public import PaperFormalization.Internal.Section5UHFinalSymFaceStep
public import PaperFormalization.Internal.Section5UHFinalMinus
public import Mathlib.Tactic.Linarith

/-! # Lemma 5.5, symmetric clauses, from the two symmetric internal steps

`section5_uniform_holder_symmetric_of_inputs_of_steps`: the symmetric assembly target
`section5_uniform_holder_symmetric_of_inputs_statement` (both `3 ≤ n` and `n = 2` conjuncts) follows from the
symmetric thin-gap step and the symmetric face step. Same route as the general clause: `β := min β_thin β_face`
(fixed before `γ`, resp. after `Γ`), plus phase from the thin step (`ε < η`) or the thick-gap estimate at `(η, β)` (`ε ≥ η`), minus
phase from `section5_uh_final_minus_phase` (the Section 2 inclusion Hölder estimate and the inclusion Neumann
`C^{1,β}` estimate) fed with the face representative; all constants
are chosen before `γ` (resp. after `Γ` and before `γ`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section5_uh_final_symmetric_ge3_of_steps
    (hThin : section5_uh_symmetric_thin_statement) (hFace : section5_uh_symmetric_face_statement)
    (h51 : section5_reduced_decay_statement) (hS3 : section3_local_estimates_statement)
    (hTi : section2_inclusion_holder_statement) (hTl : section2_local_regularity_statement)
    (hN6 : thick_gap_plus_phase_statement) (hNeu : inclusion_neumann_c1beta_statement) :
    section5_uniform_holder_symmetric_ge3_statement := by
  intro n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded
    hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ hn3
  have hob1 := (hThin h51 hS3 hTi hTl hN6 hNeu n hn σ hσ hσ_lt μ R₀ k₀ c₁
    hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz
    γ₀ hγ₀).1 hn3
  obtain ⟨η, hη, β₁, hβ₁, hβ₁σ, hthin⟩ := hob1
  have hob2 := (hFace h51 hS3 hTi hTl hN6 hNeu n hn σ hσ hσ_lt μ R₀ k₀ c₁
    hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz
    γ₀ hγ₀).1 hn3
  obtain ⟨β₂, hβ₂, -, hface⟩ := hob2
  have hβ : 0 < min β₁ β₂ := lt_min hβ₁ hβ₂
  have hβσ : min β₁ β₂ ≤ σ := (min_le_left _ _).trans hβ₁σ
  have hob3 := hthin (min β₁ β₂) hβ (min_le_left _ _)
  obtain ⟨CT, hCT, hthinβ⟩ := hob3
  have hob4 := hface (min β₁ β₂) hβ (min_le_right _ _)
  obtain ⟨CF, hCF, hfaceβ⟩ := hob4
  have hob5 := hN6 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain
    hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ η hη (min β₁ β₂) hβ hβσ
  obtain ⟨CN, hCN, hN6β⟩ := hob5
  have hob6 := section5_uh_final_minus_phase hTi hNeu n hn σ (min β₁ β₂) hβ hβσ hσ_lt
    γ₀ k₀ hγ₀ hk₀ B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz
  obtain ⟨Cm, hCm, hminus⟩ := hob6
  clear hthin hface hN6 hThin hFace h51 hS3 hTi hTl hNeu
  have hCm' : 0 < Cm * (CF + 1) := mul_pos hCm (by linarith only [hCF])
  refine ⟨max CT CN + Cm * (CF + 1), add_pos (lt_max_of_lt_left hCT) hCm', ?_⟩
  intro γ hγ hγγ₀
  refine ⟨min β₁ β₂, hβ, hβσ, ?_⟩
  intro Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε a D hplacement hD_lipschitz hD_inside
    hclearance hclearance_one hgap_value U hgap_chart k hk hk_lower SΩ φ f hf hf_c11 u hsol j refl
    hUsym hodd hoddM
  have hplus : ∃ vPlus : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 vPlus U ∧
      vPlus =ᵐ[volume.restrict U] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      section3HolderNorm (min β₁ β₂) (section3GapSet U a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4)) vPlus ≤
        ENNReal.ofReal (max CT CN) * section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f := by
    by_cases hεη : ε < η
    · have hob7 := hthinβ γ hγ hγγ₀ Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces
        ε hε hεη a D hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart
        k hk hk_lower φ f hf hf_c11 u hsol j hUsym hodd hoddM
      obtain ⟨v, hv1, hv2, hv3⟩ := hob7
      exact ⟨v, hv1, hv2, hv3.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) zero_le)⟩
    · have hob8 := hN6β γ hγ hγγ₀ Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces
        ε hε (not_lt.mp hεη) a D hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value
        hgap_chart k hk hk_lower φ f hf hf_c11 u hsol
      obtain ⟨v, hv1, hv2, hv3⟩ := hob8
      exact ⟨v, hv1, hv2, hv3.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) zero_le)⟩
  obtain ⟨vPlus, hP1, hP2, hP3⟩ := hplus
  have hob9 := hfaceβ γ hγ hγγ₀ Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces
    ε hε a D hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk
    hk_lower φ f hf hf_c11 u hsol j hUsym hodd hoddM
  obtain ⟨w, hwc, hwae, hwH⟩ := hob9
  have hob10 := hminus R₀ Q (fun i => (h i).val) hfaces ε hε a D hplacement
    hD_lipschitz hD_inside hclearance hgap_value γ hγ hγγ₀ k hk hk_lower φ f hf hf_c11 u hsol
    CF w hCF.le hwc hwae hwH
  obtain ⟨vMinus, hM1, hM2, hM3⟩ := hob10
  refine ⟨vPlus, vMinus, hP1, hP2, hM1, hM2, ?_⟩
  intro Aφ
  refine ⟨hP3.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_right hCm'.le)) zero_le), ?_⟩
  intro i
  refine (hM3 i).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (le_max_of_le_left hCT.le)) (hk i).le

theorem section5_uh_final_symmetric_two_of_steps
    (hThin : section5_uh_symmetric_thin_statement) (hFace : section5_uh_symmetric_face_statement)
    (h51 : section5_reduced_decay_statement) (hS3 : section3_local_estimates_statement)
    (hTi : section2_inclusion_holder_statement) (hTl : section2_local_regularity_statement)
    (hN6 : thick_gap_plus_phase_statement) (hNeu : inclusion_neumann_c1beta_statement) :
    section5_uniform_holder_symmetric_two_statement := by
  intro n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded
    hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ hn2 Γ hΓ
  have hob11 := (hThin h51 hS3 hTi hTl hN6 hNeu n hn σ hσ hσ_lt μ R₀ k₀ c₁
    hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz
    γ₀ hγ₀).2 hn2
  obtain ⟨η, hη, hthinΓ⟩ := hob11
  have hob12 := hthinΓ Γ hΓ
  obtain ⟨β₁, hβ₁, hβ₁σ, hthin⟩ := hob12
  have hob13 := (hFace h51 hS3 hTi hTl hN6 hNeu n hn σ hσ hσ_lt μ R₀ k₀ c₁
    hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz
    γ₀ hγ₀).2 hn2 Γ hΓ
  obtain ⟨β₂, hβ₂, -, hface⟩ := hob13
  have hβ : 0 < min β₁ β₂ := lt_min hβ₁ hβ₂
  have hβσ : min β₁ β₂ ≤ σ := (min_le_left _ _).trans hβ₁σ
  have hob14 := hthin (min β₁ β₂) hβ (min_le_left _ _)
  obtain ⟨CT, hCT, hthinβ⟩ := hob14
  have hob15 := hface (min β₁ β₂) hβ (min_le_right _ _)
  obtain ⟨CF, hCF, hfaceβ⟩ := hob15
  have hob16 := hN6 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain
    hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ η hη (min β₁ β₂) hβ hβσ
  obtain ⟨CN, hCN, hN6β⟩ := hob16
  have hob17 := section5_uh_final_minus_phase hTi hNeu n hn σ (min β₁ β₂) hβ hβσ hσ_lt
    γ₀ k₀ hγ₀ hk₀ B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz
  obtain ⟨Cm, hCm, hminus⟩ := hob17
  clear hthin hface hN6 hThin hFace h51 hS3 hTi hTl hNeu
  have hCm' : 0 < Cm * (CF + 1) := mul_pos hCm (by linarith only [hCF])
  refine ⟨min β₁ β₂, hβ, hβσ, max CT CN + Cm * (CF + 1), add_pos (lt_max_of_lt_left hCT) hCm', ?_⟩
  intro γ hγ hγγ₀ hγΓ Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε a D hplacement
    hD_lipschitz hD_inside hclearance hclearance_one hgap_value U hgap_chart k hk hk_lower SΩ φ f hf
    hf_c11 u hsol j refl hUsym hodd hoddM
  have hplus : ∃ vPlus : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 vPlus U ∧
      vPlus =ᵐ[volume.restrict U] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      section3HolderNorm (min β₁ β₂) (section3GapSet U a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4)) vPlus ≤
        ENNReal.ofReal (max CT CN) * section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f := by
    by_cases hεη : ε < η
    · have hob18 := hthinβ γ hγ hγγ₀ hγΓ Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact
        hfaces ε hε hεη a D hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value
        hgap_chart k hk hk_lower φ f hf hf_c11 u hsol j hUsym hodd hoddM
      obtain ⟨v, hv1, hv2, hv3⟩ := hob18
      exact ⟨v, hv1, hv2, hv3.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) zero_le)⟩
    · have hob19 := hN6β γ hγ hγγ₀ Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces
        ε hε (not_lt.mp hεη) a D hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value
        hgap_chart k hk hk_lower φ f hf hf_c11 u hsol
      obtain ⟨v, hv1, hv2, hv3⟩ := hob19
      exact ⟨v, hv1, hv2, hv3.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) zero_le)⟩
  obtain ⟨vPlus, hP1, hP2, hP3⟩ := hplus
  have hob20 := hfaceβ γ hγ hγγ₀ hγΓ Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact
    hfaces ε hε a D hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk
    hk_lower φ f hf hf_c11 u hsol j hUsym hodd hoddM
  obtain ⟨w, hwc, hwae, hwH⟩ := hob20
  have hob21 := hminus R₀ Q (fun i => (h i).val) hfaces ε hε a D hplacement
    hD_lipschitz hD_inside hclearance hgap_value γ hγ hγγ₀ k hk hk_lower φ f hf hf_c11 u hsol
    CF w hCF.le hwc hwae hwH
  obtain ⟨vMinus, hM1, hM2, hM3⟩ := hob21
  refine ⟨vPlus, vMinus, hP1, hP2, hM1, hM2, ?_⟩
  intro Aφ
  refine ⟨hP3.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_right hCm'.le)) zero_le), ?_⟩
  intro i
  refine (hM3 i).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (le_max_of_le_left hCT.le)) (hk i).le

theorem section5_uniform_holder_symmetric_of_inputs_of_steps
    (hThin : section5_uh_symmetric_thin_statement) (hFace : section5_uh_symmetric_face_statement) :
    section5_uniform_holder_symmetric_of_inputs_statement :=
  fun h51 hS3 hTi hTl hN6 hNeu =>
    ⟨section5_uh_final_symmetric_ge3_of_steps hThin hFace h51 hS3 hTi hTl hN6 hNeu,
      section5_uh_final_symmetric_two_of_steps hThin hFace h51 hS3 hTi hTl hN6 hNeu⟩

end PaperFormalization.Internal

end
