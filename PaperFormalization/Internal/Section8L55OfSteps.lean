module

public import PaperFormalization.Internal.Section8L55FaceNear
public import PaperFormalization.Internal.Section8L55MinusStatement
public import Mathlib.Tactic.Linarith

/-! # The variable Lemma 5.5 (general clause) from the near, face and minus steps

`section8_l55_of_steps`: copy of the Section 5 `section5_uniform_holder_general_of_inputs_of_steps` for the variable problem.
`β := min (min β_near β_face) β_minus`; plus phase from the near step (thin step for `ε < η`, the thick plus-phase for `ε ≥ η`,
`section8_l55_near_of_thin`); minus phase from the minus step fed with the face representative.
`section8_uniform_holder_of_nodes_of_steps`: the variable Lemma 5.5 `_of_nodes` contract from the `_of_nodes` forms of the
thin, face and minus steps (application only). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

theorem section8_l55_of_steps (hNear : section8_l55_near_statement) (hFace : section8_l55_face_statement)
    (hMinus : section8_l55_minus_statement) : s8_uniform_holder_statement := by
  intro h51 hD27 hGT811 hG836 hDL hEM n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded
    hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ g hg_lower hg_c11 γbar
  have hob1 := hNear h51 hD27 hGT811 hG836 hDL hEM n hn σ hσ hσ_lt μ R₀ k₀ c₁
    hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz
    γ₀ hγ₀ g hg_lower hg_c11
  obtain ⟨β₁, hβ₁, hβ₁σ, hnear⟩ := hob1
  have hob2 := hFace h51 hD27 hGT811 hG836 hDL hEM n hn σ hσ hσ_lt μ R₀ k₀ c₁
    hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz
    γ₀ hγ₀ g hg_lower hg_c11
  obtain ⟨β₂, hβ₂, -, hface⟩ := hob2
  have hob3 := hMinus h51 hD27 hGT811 hG836 hDL hEM n hn σ hσ hσ_lt μ R₀ k₀ c₁
    hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz
    γ₀ hγ₀ g hg_lower hg_c11
  obtain ⟨β₃, hβ₃, -, hminus⟩ := hob3
  clear hNear hFace hMinus
  have hβ : 0 < min (min β₁ β₂) β₃ := lt_min (lt_min hβ₁ hβ₂) hβ₃
  have hβ1 : min (min β₁ β₂) β₃ ≤ β₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hβ2 : min (min β₁ β₂) β₃ ≤ β₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hβ3 : min (min β₁ β₂) β₃ ≤ β₃ := min_le_right _ _
  have hβσ : min (min β₁ β₂) β₃ ≤ σ := hβ1.trans hβ₁σ
  obtain ⟨CP, hCP, hnearβ⟩ := hnear _ hβ hβ1
  obtain ⟨CF, hCF, hfaceβ⟩ := hface _ hβ hβ2
  obtain ⟨Cm, hCm, hminusβ⟩ := hminus _ hβ hβ3
  clear hnear hface hminus
  have hCm' : 0 < Cm * (CF + 1) := mul_pos hCm (by linarith only [hCF])
  refine ⟨min (min β₁ β₂) β₃, hβ, hβσ, CP + Cm * (CF + 1), add_pos hCP hCm', ?_⟩
  intro Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small a D hplacement hD_lipschitz
    hD_inside hclearance hclearance_one hgap_value U hgap_chart k hk hk_lower γ hγ_ref hγ SΩ φ f hf hf_c11 u hsol
  have hob4 := hnearβ Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small a D hplacement
    hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk hk_lower
    γ hγ_ref hγ φ f hf hf_c11 u hsol
  obtain ⟨vPlus, hP1, hP2, hP3⟩ := hob4
  have hob5 := hfaceβ Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small a D
    hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk hk_lower
    γ hγ_ref hγ φ f hf hf_c11 u hsol
  obtain ⟨w, hwc, hwae, hwH⟩ := hob5
  have hob6 := hminusβ Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small
    a D hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk hk_lower
    γ hγ_ref hγ φ f hf hf_c11 u hsol CF w hCF.le hwc hwae hwH
  obtain ⟨vMinus, hM1, hM2, hM3⟩ := hob6
  refine ⟨vPlus, vMinus, hP1, hP2, hM1, hM2, ?_⟩
  intro Aφ
  refine ⟨hP3.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_right hCm'.le)) zero_le), ?_⟩
  intro i
  refine (hM3 i).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hCP.le) (hk i).le

/-- The variable Lemma 5.5 `_of_nodes` from the `_of_nodes` forms of the thin, face and minus steps (application only). -/
theorem section8_uniform_holder_of_nodes_of_steps (hThinN : section8_l55_thin_of_nodes_statement)
    (hFaceT : section8_l55_face_of_thin_statement) (hMinusN : section8_l55_minus_of_nodes_statement) :
    s8_uniform_holder_of_nodes_statement := by
  intro _hT31V _hA2V _hASTEP hTINS hLOC hLINF hBOND _hRED _hDT hN6V _hSTEPWC _hGSV hA4gV hG3V hTLOCV hAFFV
  have hThin := hThinN hA4gV hN6V hTINS hLOC hLINF hBOND hAFFV
  exact section8_l55_of_steps (section8_l55_near_of_thin hThin hN6V hBOND)
    (hFaceT hThin hN6V hTLOCV hLINF hBOND) (hMinusN hTINS hG3V hLINF hBOND)

end PaperFormalization.Internal

end
