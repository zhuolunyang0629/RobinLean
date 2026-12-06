module

public import PaperFormalization.Internal.Section8StatementsTop
public import PaperFormalization.Internal.Section8NFFinal
public import PaperFormalization.Internal.Section8E1
public import PaperFormalization.Internal.Section8MCTop
public import PaperFormalization.Internal.Section8J0LocalEstimates
public import PaperFormalization.Internal.Section8DtTransfer
public import PaperFormalization.Internal.Section8RedMain
public import PaperFormalization.Internal.Section8Linf
public import PaperFormalization.Internal.Section8Bond
public import PaperFormalization.Internal.Section8TinsMain
public import PaperFormalization.Internal.Section8GSVGrad
public import PaperFormalization.Internal.Section8A2Top
public import PaperFormalization.Internal.Section8S3CVCentre
public import PaperFormalization.Internal.Section8StepWCMain
public import PaperFormalization.Internal.Section8A4gTop
public import PaperFormalization.Internal.Section8Sep0
public import PaperFormalization.Internal.Section8N6ThickPlus
public import PaperFormalization.Internal.Section8TinVMain
public import PaperFormalization.Internal.Section8SepVMain
public import PaperFormalization.Internal.Section8TLocParts
public import PaperFormalization.Internal.Section8AStepGCore
public import PaperFormalization.Internal.Section8LocGlobal
public import PaperFormalization.Internal.Section8G3Gradient
public import PaperFormalization.Internal.Section8AffBridge
public import PaperFormalization.Internal.Section8L55OfNodes
public import PaperFormalization.Internal.Section8SetupFinal
public import PaperFormalization.Internal.Section8Thick
public import PaperFormalization.Internal.Section8StepWSFinal
public import PaperFormalization.Internal.Section8StepWSCFinal
public import PaperFormalization.Internal.Section8AStepS
public import PaperFormalization.Internal.Section8StepWG
public import PaperFormalization.Internal.Section8IterVS
public import PaperFormalization.Internal.Section8CritVS
public import PaperFormalization.Internal.Section8IterVG
public import PaperFormalization.Internal.Section5MainDir
public import PaperFormalization.Internal.Section5ZeroBoundaryScaled
public import PaperFormalization.Internal.Section5MainStepSymA5G
public import PaperFormalization.Internal.Section5MainSmallAlpha
public import PaperFormalization.Internal.Section8UnitSymmetric
public import PaperFormalization.Internal.Section8UnitGeneral
public import PaperFormalization.Internal.Section8Smul
public import PaperFormalization.Internal.Section8M1VSymmetric
public import PaperFormalization.Internal.Section8M1VGeneral

/-! # Section 8 final assembly: Theorems 8.1 and 8.2 from the six inputs

`section8_thm_variable_symmetric_of_inputs : A52.thm_variable_symmetric_of_inputs_statement` and
`section8_thm_variable_general_of_inputs : A52.thm_variable_general_of_inputs_statement`, by application only of the
proved sub-theorems (against the current statement modules):

* The input-free derived contracts: the variable Theorem 3.1, the reduced equation, the inclusion Hölder estimate, the initial gradient bound, the vertical bound, the centre-gradient estimate, the crude weighted step, the general thin plus-phase, the thick plus-phase, the separated estimate (through the variable inclusion estimate), the local regularity estimate,
  the variable Lemma 5.5, the thin-gap setup, the thick-gap estimate, the symmetric iteration, the critical symmetric iteration, the general iteration are first proved as theorems below, each one application of its
  `_of_nodes` theorem to the proved leaves;
* The amended contracts are used in their current form: the local regularity estimate `s8_local_regularity_of_nodes_statement` is
  the separated estimate → the `L∞` bound → the local regularity estimate (`section8_local_regularity_of_nodes_linf`), and the separated estimate is
  `section8_separated_local_regularity_of_nodes` (the preliminary separated estimate → the variable inclusion estimate → the `L∞` bound → the separated estimate) with the variable inclusion estimate from
  `section8_inclusion_holder_c1beta` (the `L∞` bound → the variable inclusion estimate);
* The reduced-level hypotheses `alpha_regimes_statement`, `reduced_dirichlet_exists_statement`,
  `section5_zero_boundary_scaled_bound_statement`, `patch_l2_from_profile_statement` are proved theorems;
* The six inputs (Proposition 5.1, Dong 2.7, GT 8.11, GT 8.36, Dong–Li, Evans–Morrey) stay premises, in the order of the
  `_of_inputs` statements, and are passed to the symmetric unit case / the general unit case unchanged. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-! ## Input-free derived contracts -/

/-- The variable Theorem 3.1 from the first estimate (from the Neumann form identity) and the mean control. -/
theorem section8_local_estimates : A52.s8_local_estimates_statement :=
  section8_local_estimates_of_nodes (section8_first_estimate_of_nodes s8_neumann_form) section8_mean_control

/-- The reduced equation from the datum transfer. -/
theorem section8_reduced_equation : A52.s8_reduced_equation_statement :=
  section8_reduced_equation_of_dt section8_datum_transfer

/-- The inclusion Hölder estimate from the `L∞` bound and the face bonding. -/
theorem section8_inclusion_holder : A52.s8_inclusion_holder_statement :=
  section8_inclusion_holder_of_nodes section8_linf section8_bonding_faces

/-- The initial gradient bound from the variable Theorem 3.1. -/
theorem section8_grad_start : A52.s8_grad_start_statement :=
  section8_grad_start_of_nodes section8_local_estimates

/-- The vertical bound from the variable Theorem 3.1. -/
theorem section8_vertical_bound : A52.s8_vertical_bound_statement :=
  section8_vertical_bound_of_nodes section8_local_estimates

/-- The centre-gradient estimate from the variable Theorem 3.1. -/
theorem section8_centre_gradient : A52.s8_centre_gradient_statement :=
  section8_centre_gradient_of_nodes section8_local_estimates

/-- The crude weighted step from the reduced equation. -/
theorem section8_crude_weighted : A52.s8_crude_weighted_statement :=
  section8_crude_weighted_of_nodes section8_reduced_equation

/-- The general thin plus-phase from the variable Theorem 3.1, the initial gradient bound, the vertical bound, the crude weighted step. -/
theorem section8_thin_plus_phase_general : A52.s8_thin_plus_phase_general_statement :=
  section8_thin_plus_phase_general_of_nodes section8_local_estimates section8_grad_start
    section8_vertical_bound section8_crude_weighted

/-- The thick plus-phase from the preliminary separated estimate and the `L∞` bound. -/
theorem section8_thick_plus_phase : A52.s8_thick_plus_phase_statement :=
  section8_thick_plus_phase_of_nodes section8_separated_local_holder section8_linf

/-- The separated estimate from the preliminary separated estimate, the variable inclusion estimate (from the `L∞` bound) and the `L∞` bound. -/
theorem section8_separated_local_regularity : A52.s8_separated_local_regularity_statement :=
  section8_separated_local_regularity_of_nodes section8_separated_local_holder
    (section8_inclusion_holder_c1beta section8_linf) section8_linf

/-- The local regularity estimate from the separated estimate and the `L∞` bound (amended contract). -/
theorem section8_local_regularity : A52.s8_local_regularity_statement :=
  section8_local_regularity_of_nodes_linf section8_separated_local_regularity section8_linf

/-- The variable Lemma 5.5 from its sixteen sub-contracts, in the premise order of `s8_uniform_holder_of_nodes_statement`
(the variable Theorem 3.1, the vertical bound, the abstract general step, the inclusion Hölder estimate, the global-to-local passage, the `L∞` bound, the face bonding, the reduced equation, the datum transfer, the thick plus-phase, the crude weighted step, the initial gradient bound, the general thin plus-phase, the inclusion gradient estimate, the local regularity estimate, the affine bridge). -/
theorem section8_uniform_holder : A52.s8_uniform_holder_statement :=
  section8_uniform_holder_of_nodes section8_local_estimates section8_vertical_bound section8_step_general
    section8_inclusion_holder section8_global_to_local section8_linf section8_bonding_faces
    section8_reduced_equation section8_datum_transfer section8_thick_plus_phase section8_crude_weighted
    section8_grad_start section8_thin_plus_phase_general section8_inclusion_gradient section8_local_regularity
    section8_affine_bridge

/-- The thin-gap setup from the variable Lemma 5.5, the inclusion Hölder estimate, the reduced equation, the datum transfer, the affine bridge, the global-to-local passage, the face bonding, the `L∞` bound. -/
theorem section8_thin_setup : A52.s8_thin_setup_statement :=
  section8_thin_setup_of_nodes section8_uniform_holder section8_inclusion_holder section8_reduced_equation
    section8_datum_transfer section8_affine_bridge section8_global_to_local section8_bonding_faces section8_linf

/-- The thick-gap estimate from the separated estimate, the `L∞` bound, the face bonding, the inclusion Hölder estimate. -/
theorem section8_thick_gap : A52.s8_thick_gap_statement :=
  section8_thick_gap_of_nodes section8_separated_local_regularity section8_linf section8_bonding_faces
    section8_inclusion_holder

/-- The symmetric iteration from the weighted symmetric step, the abstract symmetric step, the centre-gradient estimate, the initial gradient bound. -/
theorem section8_iteration_symmetric : A52.s8_iteration_symmetric_statement :=
  section8_iteration_symmetric_of_nodes section8_weighted_symmetric section8_step_symmetric
    section8_centre_gradient section8_grad_start

/-- The critical symmetric iteration from the weighted symmetric step, the crude weighted step, the abstract symmetric step, the centre-gradient estimate, the initial gradient bound and the proved reduced-level Dirichlet existence, zero-boundary bound and patch `L²` estimate from the profile. -/
theorem section8_critical_symmetric : A52.s8_critical_symmetric_statement :=
  section8_critical_symmetric_of_nodes section8_weighted_symmetric section8_weighted_symmetric_split
    section8_step_symmetric section8_centre_gradient section8_grad_start section5_reduced_dirichlet_exists
    section5_zero_boundary_scaled_bound section5_patch_l2_from_profile

/-- The general iteration from the weighted general step, the abstract general step, the centre-gradient estimate, the initial gradient bound, the vertical bound. -/
theorem section8_iteration_general : A52.s8_iteration_general_statement :=
  section8_iteration_general_of_nodes section8_weighted_general section8_step_general section8_centre_gradient
    section8_grad_start section8_vertical_bound

/-! ## The two `_of_inputs` theorems -/

/-- Theorem 8.1 (RVS) from Proposition 5.1, Dong 2.7, GT 8.11, GT 8.36, Dong–Li, Evans–Morrey. `section8_symmetric_of_unit` applied to the face bonding,
the `L∞` bound, the scaling lemma and the symmetric unit case; the symmetric unit case applied to the thin-gap setup, the symmetric iteration, the critical symmetric iteration, the thick-gap estimate, the variable Lemma 5.5, the proved `alpha_regimes` and
the six inputs. -/
theorem section8_thm_variable_symmetric_of_inputs : A52.thm_variable_symmetric_of_inputs_statement :=
  fun hP51 hD27 hG811 hG836 hDLI hEVM =>
    section8_symmetric_of_unit section8_bonding_faces section8_linf section8_robin_variable_smul
      (section8_symmetric_unit_of_nodes section8_thin_setup section8_iteration_symmetric
        section8_critical_symmetric section8_thick_gap section8_uniform_holder section5_alpha_regimes
        hP51 hD27 hG811 hG836 hDLI hEVM)

/-- Theorem 8.2 (RVG) from the same six inputs. `section8_general_of_unit` applied to the face bonding, the `L∞` bound, the scaling lemma and the general unit case; the general unit case
applied to the thin-gap setup, the general iteration, the thick-gap estimate, the variable Lemma 5.5, the proved `alpha_regimes` and the six inputs. -/
theorem section8_thm_variable_general_of_inputs : A52.thm_variable_general_of_inputs_statement :=
  fun hP51 hD27 hG811 hG836 hDLI hEVM =>
    section8_general_of_unit section8_bonding_faces section8_linf section8_robin_variable_smul
      (section8_general_unit_of_nodes section8_thin_setup section8_iteration_general section8_thick_gap
        section8_uniform_holder section5_alpha_regimes hP51 hD27 hG811 hG836 hDLI hEVM)

end PaperFormalization.Internal

end
