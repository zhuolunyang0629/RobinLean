module

public import PaperFormalization.Internal.Section5MainSetup
public import PaperFormalization.Internal.Section5MainSmallProj
public import PaperFormalization.Internal.Section5MainSmallScale
public import PaperFormalization.Internal.Section5MainDatum
public import PaperFormalization.Internal.Section5MainAffMain
public import PaperFormalization.Internal.Section5MainNormalize
public import PaperFormalization.Internal.Section5MainIterGen
public import PaperFormalization.Internal.Section5Thick
public import PaperFormalization.Internal.Section5MainUnitFinal

/-! # Theorem 1.5: final composition

The thin-regime setup from its ingredients (the package form of Lemma 5.6, the face datum and the
affine coefficients), the normalization from the scaling lemma, and Theorem 1.5
(`thm_upperbound_2_of_inputs_statement`: the frozen `thm_upperbound_2` type conditional on Lemma 5.6,
Lemma 5.5, Proposition 5.1, Theorem 3.1, the Section 2 inclusion-regularity theorem, GT 8.36, the Dong–Li
Theorem 2.6 identity, the Evans–Morrey estimate and GT 8.11) from the normalization, the setup, the
general iteration and the thick-regime bound, via `section5_thm_upperbound_2_of_inputs_of_nodes`. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The thin-regime setup from the package form of Lemma 5.6, the face datum and the affine
coefficients. -/
theorem section5_main_thin_setup : main_thin_setup_statement :=
  section5_main_thin_setup_of_nodes section5_l56_package_of_reduction section5_inclusion_face_datum
    section5_affine_datum_lipschitz

/-- The normalization for Theorem 1.5, from the scaling lemma. -/
theorem section5_thm_upperbound_2_of_unit : thm_upperbound_2_of_unit_statement :=
  section5_thm_upperbound_2_of_unit_of_scale section5_robin_solution_smul

/-- Theorem 1.5 from its inputs. -/
theorem section5_thm_upperbound_2_of_inputs : thm_upperbound_2_of_inputs_statement :=
  section5_thm_upperbound_2_of_inputs_of_nodes section5_thm_upperbound_2_of_unit section5_main_thin_setup
    section5_main_iteration_general section5_thick_gap_gradient

end PaperFormalization.Internal

end
