module

public import PaperFormalization.Internal.Section5MainStatements5
public import PaperFormalization.Internal.Section5MainStatements6
public import PaperFormalization.Internal.Section5MainStatements7
public import PaperFormalization.Internal.Section5ReducedDecayInterfaces
public import PaperFormalization.Internal.Section5ZeroBoundaryScaled
public import PaperFormalization.Internal.Section5MainStepW
public import PaperFormalization.Internal.Section5MainStepSym
public import PaperFormalization.Internal.Section5MainStepSymS3C
public import PaperFormalization.Internal.Section5MainStepSymA5G
public import PaperFormalization.Internal.Section5MainCritOfNodes

/-! # Theorem 1.1, critical case: `main_critical_symmetric_statement` from the reduced Dirichlet problem

`section5_main_critical_symmetric_of_nodes` applied to the symmetric step (`section5_main_step_symmetric`),
the weighted step (`section5_main_reduced_weighted`), the ball `L²` bound from a profile
(`section5_patch_l2_from_profile`), the centre gradient estimate
(`section5_s3_centre_gradient`) and `section5_zero_boundary_scaled_bound`; the existence of the reduced Dirichlet solution
(`reduced_dirichlet_exists_statement`) stays a hypothesis. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- Theorem 1.1 in the critical case `μγ = 1`, conditional on the existence of the reduced Dirichlet solution. -/
theorem section5_main_critical_symmetric_of_dir :
    reduced_dirichlet_exists_statement → main_critical_symmetric_statement :=
  fun hDIR => section5_main_critical_symmetric_of_nodes section5_main_step_symmetric
    section5_main_reduced_weighted section5_patch_l2_from_profile section5_s3_centre_gradient
    section5_zero_boundary_scaled_bound hDIR

end PaperFormalization.Internal

end
