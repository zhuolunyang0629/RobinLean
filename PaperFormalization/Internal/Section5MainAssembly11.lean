module

public import PaperFormalization.Internal.Section5MainAssembly15
public import PaperFormalization.Internal.Section5MainCritClosed
public import PaperFormalization.Internal.Section5MainIterSym
public import PaperFormalization.Internal.Section5MainNormalizeSym

/-! # Theorem 1.1: final composition

The normalization step, from the scaling lemma (with the reflection-invariance lemma inside), and
Theorem 1.1 (`thm_upperbound_of_inputs_statement`: the frozen `thm_upperbound` type conditional on
Lemma 5.6, Lemma 5.5, Proposition 5.1, Theorem 3.1, the Section 2 inclusion-regularity theorem, GT 8.36,
the Dong–Li Theorem 2.6 identity and the Evans–Morrey estimate) from the normalization, the thin-regime
setup (`Section5MainAssembly15`), the symmetric iteration, the critical case (closed with the reduced
Dirichlet problem, `Section5MainCritClosed`) and the thick-regime bound, via
`section5_thm_upperbound_of_inputs_of_nodes`. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The normalization for Theorem 1.1, from the scaling lemma. -/
theorem section5_thm_upperbound_of_unit : thm_upperbound_of_unit_statement :=
  section5_thm_upperbound_of_unit_of_scale section5_robin_solution_smul

/-- Theorem 1.1 from its inputs. -/
theorem section5_thm_upperbound_of_inputs : thm_upperbound_of_inputs_statement :=
  section5_thm_upperbound_of_inputs_of_nodes section5_thm_upperbound_of_unit section5_main_thin_setup
    section5_main_iteration_symmetric section5_main_critical_symmetric section5_thick_gap_gradient

end PaperFormalization.Internal

end
