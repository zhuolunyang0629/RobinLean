module

public import PaperFormalization.Internal.Section6MainStatements
public import PaperFormalization.Internal.Section6MainStatements2
public import PaperFormalization.Internal.Section6MainThm14Normalized
public import PaperFormalization.Internal.Section6MainNormalize
public import PaperFormalization.Internal.Section6MainIterGen2
public import PaperFormalization.Internal.Section5MainAssembly15

/-! # Theorem 1.4 from the inputs, reduced to the critical case

Compositions for Theorem 1.4: the normalisation composed with the unit-datum theorem with the unit statement as hypothesis, the
`_of_nodes` form (normalisation, setup, iteration, critical case and thick case as hypotheses), and the closed form in which every ingredient
except the critical case is discharged by a proved theorem: normalisation from the scaling lemma (`section5_robin_solution_smul`), setup
(`section5_main_thin_setup`), iteration (`section6_main_iteration_general2`) and the thick case
(`section5_thick_gap_gradient`). -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- Theorem 1.4 from the normalisation and the unit-datum theorem. -/
theorem section6_thm_upperbound_3_of_inputs_of_unit :
    thm_upperbound_3_of_unit_statement → thm_upperbound_3_unit_of_inputs_statement →
    thm_upperbound_3_of_inputs_statement := by
  intro hM1 hU hL56 hL55 hP51 hP62 hS3 hTi hGT811 hGT hE1 hE2
  exact hM1 (hU hL56 hL55 hP51 hP62 hS3 hTi hGT811 hGT hE1 hE2)

/-- Theorem 1.4 from the inputs (`_of_nodes` form): normalisation, setup, iteration, critical case, thick case. -/
theorem section6_thm_upperbound_3_of_inputs_of_nodes :
    thm_upperbound_3_of_unit_statement → main_thin_setup_statement →
    main_iteration_general2_statement → main_critical_general2_statement →
    thick_gap_gradient_statement → thm_upperbound_3_of_inputs_statement := by
  intro hM1 hSETUP hITER hCRIT hTHICK
  exact section6_thm_upperbound_3_of_inputs_of_unit hM1
    (section6_thm_upperbound_3_unit_of_nodes hSETUP hITER hCRIT hTHICK)

/-- Normalisation for Theorem 1.4, from scaling. -/
theorem section6_thm_upperbound_3_of_unit : thm_upperbound_3_of_unit_statement :=
  section6_thm_upperbound_3_of_unit_of_scale section5_robin_solution_smul

/-- Theorem 1.4 from its inputs, given the critical case (the only remaining ingredient). -/
theorem section6_thm_upperbound_3_of_inputs_of_crit :
    main_critical_general2_statement → thm_upperbound_3_of_inputs_statement := fun hCRIT =>
  section6_thm_upperbound_3_of_inputs_of_nodes section6_thm_upperbound_3_of_unit
    section5_main_thin_setup section6_main_iteration_general2 hCRIT section5_thick_gap_gradient

end PaperFormalization.Internal

end
