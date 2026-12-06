module

public import PaperFormalization.Internal.Section8StepWSMain
public import PaperFormalization.Internal.Section8StepWSOddProof

/-! # STEPW-S (Section 8): the weighted symmetric producer

`section8_weighted_symmetric : A52.s8_weighted_symmetric_statement`, the composition of the
oddness bound `section8_stepws_oddness` with `section8_weighted_symmetric_of_odd`. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

theorem section8_weighted_symmetric : A52.s8_weighted_symmetric_statement :=
  section8_weighted_symmetric_of_odd section8_stepws_oddness

end PaperFormalization.Internal

end
