module

public import PaperFormalization.Internal.Section3FirstEstimate
public import PaperFormalization.Internal.Section3NeumannFormFacesFinal

/-! # Section 3 first estimate, unconditional on the Neumann form

`section3_first_estimate_of_neumann_form` takes the body of the Neumann form statement as
the explicit hypothesis `section3_first_estimate_neumann_input`; that body is identical to
`section3_neumann_form_statement`, so the proved Neumann form theorem `section3_neumann_form`
discharges it definitionally. The Dong premise remains the first hypothesis of
`section3_first_estimate_statement`. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The first estimate (3.1) at every legal centre, conditional only on the Dong premise. -/
theorem section3_first_estimate : section3_first_estimate_statement :=
  section3_first_estimate_of_neumann_form section3_neumann_form

end PaperFormalization.Internal

end
