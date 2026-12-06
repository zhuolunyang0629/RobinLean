module

public import PaperFormalization.Internal.Section3TraceFibreC1Endpoints
public import PaperFormalization.Internal.Section3FaceIntegralC1Statement


set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- For C¹ graphs the flattened H¹ function has fibre endpoint values equal to its traces. -/
theorem section3_trace_fibre_endpoints : section3_trace_fibre_endpoints_statement := by
  intro n hn ε R c₁ c₂ hε hR hc₁ hc₂ h hgeom a Q W hb hl hW u
  exact section3C1_trace_fibre_endpoints hn hε hR hc₁ hc₂ h hgeom a Q W
    ⟨section4FlatteningY Q ε R, section4FlatteningY_isOpen Q⟩ hb hl
    (hW.trans (section3C1_flatteningW_eq a Q ε R h).symm) rfl u

end PaperFormalization.Internal

end
