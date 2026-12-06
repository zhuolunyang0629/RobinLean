module

public import PaperFormalization.Internal.Section8SetupOfParts
public import PaperFormalization.Internal.Section8SetupAff
public import PaperFormalization.Internal.Section8SetupForcing
public import PaperFormalization.Internal.Section8SetupPkg
public import PaperFormalization.Internal.Section8SetupSym

/-! # Section 8 thin-regime setup: `A52.s8_thin_setup_of_nodes_statement`

The composition `section8_thin_setup_of_parts` with its five sub-statements discharged: the coefficient cancellation
`section8_affine_coefficients`, the datum bounds `section8_affine_datum_bounds`, the forcing bounds `section8_affine_forcing_bounds`,
the package `section8_reduced_package_of_red` (from the variable reduced equation), the symmetric add-on `section8_setup_sym`. -/

set_option autoImplicit false

public section

open PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- The thin-regime local package of the variable problem, from `s8_uniform_holder_statement`, `s8_inclusion_holder_statement`,
`s8_reduced_equation_statement`, `s8_affine_bridge_statement`, `s8_global_to_local_statement`, `s8_bonding_faces_statement` and
`s8_linf_statement` (`s8_datum_transfer_statement` is not used). -/
theorem section8_thin_setup_of_nodes : s8_thin_setup_of_nodes_statement :=
  section8_thin_setup_of_parts section8_affine_coefficients section8_affine_datum_bounds
    section8_affine_forcing_bounds section8_reduced_package_of_red section8_setup_sym

end PaperFormalization.Internal

end
