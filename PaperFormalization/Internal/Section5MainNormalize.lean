module

public import PaperFormalization.Internal.Section5MainStatements
public import PaperFormalization.Internal.Section5MainStatements2
public import PaperFormalization.Internal.Section5MainNormalizeAux
public import PaperFormalization.Internal.Section5UHBridgeC11Datum
public import PaperFormalization.Internal.Section5UHBridgePlacement
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Theorem 1.5: normalization

`section5_thm_upperbound_2_of_unit_of_scale` proves `thm_upperbound_2_of_unit_statement` from the scaling lemma
(`robin_solution_smul_statement`): `Aφ < ⊤` (`section5_c11_datum_boundary_norm`); `Aφ = 0` gives `u₊ = 0` a.e. and `v := 0`; otherwise the unit
statement is applied to `(φ, f, u) / Aφ` and `v := Aφ • v′` (same constant). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

/-- Normalization for Theorem 1.5: the unit-datum statement implies the frozen statement (normalization
`φ ↦ φ / Aφ`), given the scaling lemma. -/
theorem section5_thm_upperbound_2_of_unit_of_scale (hscale : robin_solution_smul_statement) :
    thm_upperbound_2_of_unit_statement := by
  intro hunit n hn hn₃ σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω
    hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ hγ
  have hU0 := hunit n hn hn₃ σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω
    hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ hγ
  obtain ⟨C, hC, hCu⟩ := hU0
  refine ⟨C, hC, ?_⟩
  intro Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small a D hplacement hD_lipschitz
    hD_inside hclearance hclearance_one hgap_value U hgap_chart k hk hk_lower SΩ φ f hf hf_c11 u hsol
  have hfin := (section5_c11_datum_boundary_norm n 1 le_rfl Ω hΩ_bounded f hf_c11).2
  by_cases hA0 : Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f = 0
  · have hDd := section5_placement_transport n R₀ ε a Q (fun i => (h i).val) B D hB_domain hfaces hplacement
    obtain ⟨hD_domain, -, -⟩ := hDd
    have hz := section5_norm_zero_plus n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
      ⟨ε, hε, hgap_value⟩ hΩ_domain hD_domain γ hγ k hk φ u hsol f hf hA0
    refine ⟨0, contDiffOn_const, hz.symm, ?_⟩
    intro x hx q Aφ α₀
    exact ⟨section5_norm_clause_zero, section5_norm_clause_zero⟩
  · have hex : ∃ A : ℝ, 0 < A ∧
        Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f = ENNReal.ofReal A :=
      ⟨_, ENNReal.toReal_pos hA0 hfin.ne, (ENNReal.ofReal_toReal hfin.ne).symm⟩
    obtain ⟨A, hApos, hAeq⟩ := hex
    have hsol' := hscale n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
      ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u A⁻¹ hsol
    have hf' := section5_norm_datum_smul φ f hf A⁻¹
    have hc11' := section5_norm_c11_smul _ f A⁻¹ hf_c11
    have hn1 := section5_norm_unit (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f hApos hAeq
    have hV := hCu Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small a D hplacement
      hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk hk_lower (A⁻¹ • φ)
      (A⁻¹ • f) hf' hc11' _ hsol' hn1
    obtain ⟨v', hv'C, hv'ae, hv'bd⟩ := hV
    refine ⟨A • v', hv'C.const_smul A,
      section5_norm_ae_back hApos.ne' hv'ae (section5_norm_smul_plus u A⁻¹), ?_⟩
    intro x hx q Aφ α₀
    have hb := hv'bd x hx
    obtain ⟨hb1, hb2⟩ := hb
    exact ⟨section5_norm_clause hb1 hn1 hAeq hApos, section5_norm_clause hb2 hn1 hAeq hApos⟩

end PaperFormalization.Internal

end
