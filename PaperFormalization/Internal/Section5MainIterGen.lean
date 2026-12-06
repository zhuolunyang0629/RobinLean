module

public import PaperFormalization.Internal.Section5MainStatements6
public import PaperFormalization.Internal.Section5MainStepGen
public import PaperFormalization.Internal.Section5MainIterGenCore

/-! # Theorem 1.5, iteration: `main_iteration_general_statement`

`section5_main_iteration_general_of_step` applied to the general step (`section5_main_step_general`). -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The iteration for Theorem 1.5, from the general step. -/
theorem section5_main_iteration_general : main_iteration_general_statement :=
  section5_main_iteration_general_of_step section5_main_step_general

end PaperFormalization.Internal

end
