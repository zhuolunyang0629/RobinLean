module

public import PaperFormalization.Internal.Section6MainFinal14
public import PaperFormalization.Internal.Section6MainCrit2

/-! # Theorem 1.4: final composition

`thm_upperbound_3_of_inputs_statement` (the `thm_upperbound_3` type conditional on Lemma 5.6, Lemma 5.5, Proposition 5.1, Proposition 6.2,
Theorem 3.1, the inclusion Hölder estimate, GT 8.11, GT 8.36, Dong–Li 2.6 and the Evans–Morrey estimate) from `section6_thm_upperbound_3_of_inputs_of_crit` and the closed
critical case `section6_main_critical_general2`. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- Theorem 1.4 from its inputs (FINAL-14). -/
theorem section6_thm_upperbound_3_of_inputs : thm_upperbound_3_of_inputs_statement :=
  section6_thm_upperbound_3_of_inputs_of_crit section6_main_critical_general2

end PaperFormalization.Internal

end
