module

public import PaperFormalization.Internal.GT836ConormalFrame
public import PaperFormalization.Internal.GT836ConormalPatch

/-! # The local conormal estimate (GT 8.36 input as the statement's own hypothesis)

Composition of the frame transport (`gt836_local_conormal_of_coordinate_patch`) with the coordinate
patch (`gt836_v10_coordinate_patch`). -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The local conormal estimate: `gt836_local_conormal_statement`, whose first hypothesis is the GT 8.36 input. -/
theorem gt836_local_conormal : gt836_local_conormal_statement :=
  gt836_local_conormal_of_coordinate_patch gt836_v10_coordinate_patch

end PaperFormalization.Internal
