module

public import PaperFormalization.Internal.Section5MainStatements2
public import PaperFormalization.Internal.Section5MainStatements7
public import PaperFormalization.Internal.Section5MainThm11Normalized
public import PaperFormalization.Internal.Section5MainThm15Normalized

/-! # Theorems 1.1 / 1.5 from the inputs, given the normalization

Compositions of the normalization with Theorem 1.1 resp. Theorem 1.5 at `sup_{∂Ω}|f| = 1`, first with the
statements of the normalized theorems as hypotheses, then with the `_of_nodes` theorems inlined (the setup,
the symmetric iteration and the critical case resp. the general iteration, and the thick-regime bound as
hypotheses). -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- Theorem 1.1 from the normalization and the normalized Theorem 1.1. -/
theorem section5_thm_upperbound_of_inputs_of_unit :
    thm_upperbound_of_unit_statement → thm_upperbound_unit_of_inputs_statement →
    thm_upperbound_of_inputs_statement := by
  intro hM1 hU hL56 hL55 hP51 hS3 hTi hGT hE1 hE2
  exact hM1 (hU hL56 hL55 hP51 hS3 hTi hGT hE1 hE2)

/-- Theorem 1.5 from the normalization and the normalized Theorem 1.5. -/
theorem section5_thm_upperbound_2_of_inputs_of_unit :
    thm_upperbound_2_of_unit_statement → thm_upperbound_2_unit_of_inputs_statement →
    thm_upperbound_2_of_inputs_statement := by
  intro hM1 hU hL56 hL55 hP51 hS3 hTi hGT811 hGT hE1 hE2
  exact hM1 (hU hL56 hL55 hP51 hS3 hTi hGT811 hGT hE1 hE2)

/-- Theorem 1.1 from the inputs, from the normalization, the setup, the symmetric iteration, the critical case
and the thick-regime bound (`_of_nodes` form). -/
theorem section5_thm_upperbound_of_inputs_of_nodes :
    thm_upperbound_of_unit_statement → main_thin_setup_statement →
    main_iteration_symmetric_statement → main_critical_symmetric_statement →
    thick_gap_gradient_statement → thm_upperbound_of_inputs_statement := by
  intro hM1 hSETUP hITER hCRIT hTHICK
  exact section5_thm_upperbound_of_inputs_of_unit hM1
    (section5_thm_upperbound_unit_of_nodes hSETUP hITER hCRIT hTHICK)

/-- Theorem 1.5 from the inputs, from the normalization, the setup, the general iteration and the thick-regime
bound (`_of_nodes` form). -/
theorem section5_thm_upperbound_2_of_inputs_of_nodes :
    thm_upperbound_2_of_unit_statement → main_thin_setup_statement →
    main_iteration_general_statement → thick_gap_gradient_statement →
    thm_upperbound_2_of_inputs_statement := by
  intro hM1 hSETUP hITG hTHICK
  exact section5_thm_upperbound_2_of_inputs_of_unit hM1
    (section5_thm_upperbound_2_unit_of_nodes hSETUP hITG hTHICK)

end PaperFormalization.Internal

end
