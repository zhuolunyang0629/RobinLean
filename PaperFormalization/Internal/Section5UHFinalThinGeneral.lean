module

public import PaperFormalization.Internal.Section5UHFinalSteps
public import PaperFormalization.Internal.Section5UHFinalThin
public import PaperFormalization.Internal.Section5UHThinGeneralOfA2

/-! # Lemma 5.5, general clause: the thin-gap step, unconditionally

`section5_uh_general_thin : section5_uh_general_thin_statement`, from `section5_uh_general_thin_of_nodes` and the
unconditional general thin plus-phase estimate `section5_thin_plus_phase_general`. -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

theorem section5_uh_general_thin : section5_uh_general_thin_statement :=
  section5_uh_general_thin_of_nodes section5_thin_plus_phase_general

end PaperFormalization.Internal

end
