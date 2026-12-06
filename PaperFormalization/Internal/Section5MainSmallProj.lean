module

public import PaperFormalization.Internal.Section5MainStatements4

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- PROJ. Lemma 5.6 (physical) implies its package form: a projection of conjuncts. -/
theorem section5_l56_package_of_reduction : l56_package_of_reduction_statement := by
  intro hP n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω
    hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ hγ
  have h1 := hP n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω
    hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ hγ
  obtain ⟨β, hβ0, hβσ, h2⟩ := h1
  refine ⟨β, hβ0, hβσ, fun Aφ hA => ?_⟩
  have h3 := h2 Aφ hA
  obtain ⟨C, hC, h4⟩ := h3
  refine ⟨C, hC, fun Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε a D hplacement
    hD_lipschitz hD_inside hclearance hclearance_one hgap_value => ?_⟩
  intro U hgap_chart k hk hk_lower SΩ φ f hf hf_c11 u hrob hsup
  have h5 := h4 Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε a D hplacement
    hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk hk_lower φ f hf
    hf_c11 u hrob hsup
  obtain ⟨g, hg, hreg, htr, hrest⟩ := h5
  obtain ⟨W, hb, hl, hW, w, hw1, hw2, Y, hY, DV, hv, hDV, hweak, vbar, F, G₁, G₂, Gt₁, Gt₂,
    hF, hG₁, hG₂, hGt₁, hGt₂, hred, hae⟩ := hrest
  refine ⟨g, hg, hreg, htr, W, hb, hl, hW, w, hw1, hw2, ?_⟩
  refine ⟨Y, hY, DV, hv, hDV, hweak, vbar, F, Gt₁, Gt₂, hF, hGt₁, hGt₂, hred, ?_⟩
  filter_upwards [hae] with t ht
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16⟩ := ht
  exact ⟨i1, i2, i3, i5, i6, i13, i14, i15, i16⟩

end PaperFormalization.Internal

end
