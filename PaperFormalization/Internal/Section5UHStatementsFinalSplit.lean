module

public import PaperFormalization.Internal.Section5UHStatementsFinal
public import PaperFormalization.Internal.Section5UHStatementsFinalGeneral
public import PaperFormalization.Internal.Section5UHStatementsFinalSymmetric
public import PaperFormalization.Internal.Section5UHStatementsFinalInside
public import PaperFormalization.Internal.Section5UHStatementsA4s
public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section2LocalRegularityOfInputsStatement
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import PaperFormalization.Internal.Section2SepHolderStatement
public import PaperFormalization.Internal.Section2InclusionNeumannStatement

/-! # Lemma 5.5: split equivalence and the assembly targets

`section5_uniform_holder_of_split` and `section5_uniform_holder_split_of` show that Lemma 5.5 is equivalent to the
conjunction of the three clause statements. The two assembly targets take the premises
`section5_reduced_decay_statement` (Proposition 5.1, from `Section5UHStatementsA4s`),
`section3_local_estimates_statement` (Theorem 3.1), `section2_inclusion_holder_statement`,
`section2_local_regularity_statement`, `section5_a01_gt811_smooth_statement` (Gilbarg–Trudinger Theorem 8.11;
general clause only), `thick_gap_plus_phase_statement` and `inclusion_neumann_c1beta_statement`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section5_uniform_holder_of_split
    (hg : section5_uniform_holder_general_statement)
    (hs3 : section5_uniform_holder_symmetric_ge3_statement)
    (hs2 : section5_uniform_holder_symmetric_two_statement) :
    section5_uniform_holder_statement := by
  intro n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀
  exact ⟨hg n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀,
    hs3 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀,
    hs2 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀⟩

/-- General clause of Lemma 5.5 from its seven premises (Proposition 5.1, Theorem 3.1, the inclusion Hölder and local regularity estimates, GT 8.11, the thick-gap plus-phase estimate and the Neumann estimate). -/
def section5_uniform_holder_general_of_inputs_statement : Prop :=
  section5_reduced_decay_statement → section3_local_estimates_statement →
  section2_inclusion_holder_statement → section2_local_regularity_statement →
  Internal.section5_a01_gt811_smooth_statement → thick_gap_plus_phase_statement →
  inclusion_neumann_c1beta_statement → section5_uniform_holder_general_statement

/-- Symmetric clauses of Lemma 5.5 from the same premises except GT 8.11. -/
def section5_uniform_holder_symmetric_of_inputs_statement : Prop :=
  section5_reduced_decay_statement → section3_local_estimates_statement →
  section2_inclusion_holder_statement → section2_local_regularity_statement →
  thick_gap_plus_phase_statement → inclusion_neumann_c1beta_statement →
  section5_uniform_holder_symmetric_ge3_statement ∧ section5_uniform_holder_symmetric_two_statement

end PaperFormalization.Internal

end
