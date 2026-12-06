module

public import PaperFormalization.Internal.Section5MainStatements5
public import PaperFormalization.Internal.Section5MainStatements6
public import PaperFormalization.Internal.Section5ReducedDecayInterfaces
public import PaperFormalization.Internal.Section5ZeroBoundaryScaled
public import PaperFormalization.Internal.Section5MainStepW
public import PaperFormalization.Internal.Section5MainStepGen
public import PaperFormalization.Internal.Section5MainStepSymS3C
public import PaperFormalization.Internal.Section5MainStepSymA5G
public import PaperFormalization.Internal.Section5MainDir
public import PaperFormalization.Internal.Section6MainStatements2
public import PaperFormalization.Internal.Section6MainCrit2OfNodes

/-! # Critical case for Theorem 1.4: `main_critical_general2_statement`, closed

`section6_main_critical_general2_of_nodes` applied to the general step (`section5_main_step_general`),
the weighted reduced step (`section5_main_reduced_weighted`), `section5_patch_l2_from_profile`,
`section5_s3_centre_gradient`, `section5_zero_boundary_scaled_bound` and
`section5_reduced_dirichlet_exists`. The inputs Proposition 5.1, Proposition 6.2, Theorem 3.1
and GT 8.11 stay premises of the statement. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- Critical case for Theorem 1.4 (`n = 2`, `μγ = 1`, thin core, no symmetry). -/
theorem section6_main_critical_general2 : main_critical_general2_statement :=
  section6_main_critical_general2_of_nodes section5_main_step_general section5_main_reduced_weighted
    section5_patch_l2_from_profile section5_s3_centre_gradient section5_zero_boundary_scaled_bound
    section5_reduced_dirichlet_exists

end PaperFormalization.Internal

end
