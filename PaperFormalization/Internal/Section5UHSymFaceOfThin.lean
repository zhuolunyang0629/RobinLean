module

public import PaperFormalization.Internal.Section5UHFinalSymFaceStep
public import PaperFormalization.Internal.Section5UHFinalSymThinStep
public import PaperFormalization.Internal.Section5UHSymFaceThree
public import PaperFormalization.Internal.Section5UHSymFaceTwo

/-! # Lemma 5.5, symmetric clauses: the face step from the symmetric thin step

`section5_uh_symface_of_thin : section5_uh_symmetric_thin_statement → section5_uh_symmetric_face_statement`:
the two clauses are `section5_uh_symface_three` (`3 ≤ n`) and `section5_uh_symface_two` (`n = 2`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section5_uh_symface_of_thin (hThin : section5_uh_symmetric_thin_statement) :
    section5_uh_symmetric_face_statement := by
  intro hT51 hS3 hTi hTL hN6 hH06 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded
    hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀
  exact ⟨section5_uh_symface_three hThin
    hT51 hS3 hTi hTL hN6 hH06 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded
    hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀,
    section5_uh_symface_two hThin
    hT51 hS3 hTi hTL hN6 hH06 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded
    hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀⟩

end PaperFormalization.Internal

end
