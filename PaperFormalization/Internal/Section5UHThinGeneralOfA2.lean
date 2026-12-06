module

public import PaperFormalization.Internal.Section5UHThinGeneral
public import PaperFormalization.Internal.Section5UHVertical

/-! # Lemma 5.5: the general thin plus-phase estimate, unconditional

Composition of `section5_thin_plus_phase_general_of_vertical` (the estimate conditional on the vertical derivative bound) with
`section5_vertical_derivative_bound`. The inputs from Proposition 5.1, Theorem 3.1 and GT 8.11 remain the statement's own premises. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The general thin plus-phase estimate (`thin_plus_phase_general_statement`). -/
theorem section5_thin_plus_phase_general : thin_plus_phase_general_statement :=
  section5_thin_plus_phase_general_of_vertical section5_vertical_derivative_bound

end PaperFormalization.Internal
