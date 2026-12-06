module

public import PaperFormalization.Internal.Section8StepWGOfParts
public import PaperFormalization.Internal.Section8StepWGCorrector
public import PaperFormalization.Internal.Section8StepWGPath

/-! # STEPW-G (Section 8): `A52.s8_weighted_general_statement`

The general weighted step with the corrector (closes A49's gap F-D): the composition
`section8_weighted_general_of_parts` applied to the proved sub-contracts S1
(`section8_stepwg_linear_corrector`) and S2 (`section8_stepwg_fibre_path`). -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

open PaperFormalization.Internal.A52

/-- STEPW-G. -/
theorem section8_weighted_general : s8_weighted_general_statement :=
  section8_weighted_general_of_parts section8_stepwg_linear_corrector section8_stepwg_fibre_path

end PaperFormalization.Internal

end
