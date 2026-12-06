module

public import PaperFormalization.Internal.Section3NeumannFormFaces
public import PaperFormalization.Internal.Section3NeumannFormMain
public import PaperFormalization.Internal.Section3FaceIntegralC1
public import PaperFormalization.Internal.Section3TraceFibreC1

/-! Section 3 Neumann form (unconditional): `section3_neumann_form_statement` from the proved face-integral and fibre-endpoint statements
theorems `section3_face_integral`, `section3_trace_fibre_endpoints` and the face step
`section3_neumann_form_faces`. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The pulled-back zero-flux (Neumann-form) equation on the base slab. -/
theorem section3_neumann_form : section3_neumann_form_statement :=
  section3_neumann_form_of_faces section3_face_integral section3_trace_fibre_endpoints
    section3_neumann_form_faces

end PaperFormalization.Internal
