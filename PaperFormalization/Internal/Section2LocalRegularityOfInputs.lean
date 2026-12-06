module

public import PaperFormalization.Internal.Section2LocalRegularityOfInputsStatement
import PaperFormalization.Internal.Section2LocalRegularityOfInputsParts
import PaperFormalization.Internal.Section2SepRegularity
import PaperFormalization.Internal.Section2FixedFamilySeparation

/-! # `section2_local_regularity_of_inputs`

The local regularity statement (the `Section2.preliminary_local_regularity` type) conditional on
exactly the GT 8.36, Dong–Li 2.6 and Evans–Morrey statements. `section2_tl_of_parts` is discharged
by the separated local regularity (`section2_separated_local_regularity`) and fixed-family
separation (`section2_fixed_family_separation`). -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- Local regularity (`section2_local_regularity_statement`, the
`Section2.preliminary_local_regularity` type) from the GT 8.36, Dong–Li and Evans–Morrey statements. -/
theorem section2_local_regularity_of_inputs : section2_local_regularity_of_inputs_statement :=
  section2_tl_of_parts section2_separated_local_regularity section2_fixed_family_separation

end PaperFormalization.Internal

end
