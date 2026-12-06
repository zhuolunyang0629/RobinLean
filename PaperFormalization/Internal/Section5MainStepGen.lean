module

public import PaperFormalization.Internal.Section5MainStatements5
public import PaperFormalization.Internal.Section5MainStatements6
public import PaperFormalization.Internal.Section5MainStepW
public import PaperFormalization.Internal.Section5MainStepSymS3C
public import PaperFormalization.Internal.Section5MainStepGenCore

/-! # Theorem 1.5, general improvement step: `main_step_general_statement`

`section5_main_step_general_of_core` applied to the weighted reduction step
(`section5_main_reduced_weighted`) and the centre gradient estimate (`section5_s3_centre_gradient`,
second estimate). The `_of_nodes` form (the profile patch estimate and the centre gradient estimate as
hypotheses) is also exported; the profile patch estimate is not needed for this step (the profile
`(ε + ρ²)^{m/2}`, `0 < m ≤ 1`, is covered by the proved patch estimate
`section5_patch_l2_from_sphere_decay`). -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The general step from the centre gradient estimate (the weighted reduction step is proved). -/
theorem section5_main_step_general_of_s3c (hS3C : s3_centre_gradient_statement) :
    main_step_general_statement :=
  section5_main_step_general_of_core section5_main_reduced_weighted hS3C

/-- The general improvement step (Theorem 1.5). -/
theorem section5_main_step_general : main_step_general_statement :=
  section5_main_step_general_of_s3c section5_s3_centre_gradient

end PaperFormalization.Internal

end
