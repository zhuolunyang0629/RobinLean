module

public import PaperFormalization.Internal.Section5L56Collar
public import PaperFormalization.Internal.Section5L56Trace
public import PaperFormalization.Internal.Section5L56Normalized
public import PaperFormalization.Internal.Section5L56FaceDatum
public import PaperFormalization.Internal.Section5L56FaceData
public import PaperFormalization.Internal.Section5L56FinalInputs

/-! # Lemma 5.6: final compositions

The face data `section5_l56_face_data` from the upper collar and the `C¹,β` regularity of the face
datum via `section5_l56_face_data_of`; then the physical and normalized Lemma 5.6 from the two
premises (the uniform Hölder estimate of Lemma 5.5 and the Section 2 inclusion-regularity theorem)
via the `_of_parts` theorems, with the face data and the face-trace clause. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The face data, from the upper collar and the `C¹,β` regularity of the face datum. -/
theorem section5_l56_face_data : section5_l56_face_data_statement :=
  section5_l56_face_data_of section5_l56_face_collar section5_l56_face_datum_c1

/-- The physical Lemma 5.6 from the uniform Hölder estimate (Lemma 5.5) and the Section 2
inclusion-regularity theorem. -/
theorem section5_physical_reduction_of_inputs : section5_physical_reduction_of_inputs_statement :=
  section5_physical_reduction_of_inputs_of_parts section5_l56_face_data section5_l56_face_trace

/-- The normalized Lemma 5.6 (μ = 1) from the same two premises. -/
theorem section5_normalized_reduction_of_inputs : section5_normalized_reduction_of_inputs_statement :=
  section5_normalized_reduction_of_inputs_of_parts section5_l56_face_data section5_l56_face_trace
    section5_l56_normalized_of_physical

end PaperFormalization.Internal

end
