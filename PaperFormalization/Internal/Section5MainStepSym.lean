module

public import PaperFormalization.Internal.Section5MainStatements5
public import PaperFormalization.Internal.Section5MainStatements6
public import PaperFormalization.Internal.Section5MainStepW
public import PaperFormalization.Internal.Section5MainStepSymCore
public import PaperFormalization.Internal.Section5MainStepSymS3C

/-! # Theorem 1.1, symmetric step: `main_step_symmetric_statement`

`section5_main_step_symmetric_of_core` applied to the weighted step (`section5_main_reduced_weighted`) and the centre
gradient estimate (`section5_s3_centre_gradient`). The `_of_nodes` form (the ball `L²` bound and the centre estimate as hypotheses) is
also exported; the ball `L²` bound from a profile is not needed for this step (the profile `ρ^m ≤ (ε + ρ²)^{m/2}`, `0 < m ≤ 1`,
is covered by the proved A5 `section5_patch_l2_from_sphere_decay`). -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The symmetric step from the centre gradient estimate (the weighted step is proved). -/
theorem section5_main_step_symmetric_of_s3c (hS3C : s3_centre_gradient_statement) :
    main_step_symmetric_statement :=
  section5_main_step_symmetric_of_core section5_main_reduced_weighted hS3C

/-- The symmetric step of Theorem 1.1. -/
theorem section5_main_step_symmetric : main_step_symmetric_statement :=
  section5_main_step_symmetric_of_s3c section5_s3_centre_gradient

end PaperFormalization.Internal

end
