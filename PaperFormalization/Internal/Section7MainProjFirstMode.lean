module

public import PaperFormalization.Internal.Section7MainProjStatements2
public import PaperFormalization.Internal.Section7MainProjIdentity
public import PaperFormalization.Internal.Section7MainProjCompose
public import PaperFormalization.Internal.Section7MainProjModify
public import PaperFormalization.Internal.Section7MainProjMoments
public import PaperFormalization.Internal.Section7MainProjRegularity

/-! # The first-mode projection: the statement `t7_first_mode_statement`

Part 1 (`section7_proj_identity`), then the forcing representatives (`section7_proj_modify`), the sphere moments (`section7_proj_moments`) and the regularity of the first modes
(`section7_proj_regularity`) and the composition `section7_proj_compose`. -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- The first-mode projection (contract `t7_first_mode_statement`). -/
theorem section7_first_mode : t7_first_mode_statement :=
  section7_proj_compose section7_proj_identity section7_proj_modify section7_proj_moments
    section7_proj_regularity

end PaperFormalization.Internal

end
