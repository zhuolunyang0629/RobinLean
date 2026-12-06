module

public import PaperFormalization.Internal.Section5MainStatements6
public import PaperFormalization.Internal.Section5MainStatements7
public import PaperFormalization.Internal.Section5MainStepSym
public import PaperFormalization.Internal.Section5MainIterSymOfStep

/-! # Theorem 1.1, symmetric iteration: `main_iteration_symmetric_statement`

`section5_main_iteration_symmetric_of_step` applied to the symmetric step (`section5_main_step_symmetric`). -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The symmetric iteration of Theorem 1.1 (`μγ ≠ 1`, thin core). -/
theorem section5_main_iteration_symmetric : main_iteration_symmetric_statement :=
  section5_main_iteration_symmetric_of_step section5_main_step_symmetric

end PaperFormalization.Internal

end
