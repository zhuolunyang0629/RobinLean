module

public import PaperFormalization.Internal.Section2InclusionNeumannC1Beta
public import PaperFormalization.Internal.GT836LocalConormal

/-! # The Neumann `C¹,β` estimate on translates of a fixed inclusion, from GT 8.36 alone

Composition of `inclusion_neumann_c1beta_of_conormal` (conditional on the local conormal estimate)
with the local conormal estimate `gt836_local_conormal`. The GT 8.36 input remains the statement's
own hypothesis. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- GT 8.36 implies the inclusion Neumann `C¹,β` estimate (`inclusion_neumann_c1beta_of_inputs_statement`). -/
theorem inclusion_neumann_c1beta_of_inputs : inclusion_neumann_c1beta_of_inputs_statement :=
  inclusion_neumann_c1beta_of_conormal gt836_local_conormal

end PaperFormalization.Internal
