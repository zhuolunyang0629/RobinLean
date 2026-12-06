module

public import PaperFormalization.Internal.Section5UHFinalGeneralOfSteps
public import PaperFormalization.Internal.Section5UHFinalSymOfSteps
public import PaperFormalization.Internal.Section5UHFinalThinGeneral
public import PaperFormalization.Internal.Section5UHFaceOfThin
public import PaperFormalization.Internal.Section5UHSymThin
public import PaperFormalization.Internal.Section5UHSymFaceOfThin

/-! # Lemma 5.5: final assembly from the seven premises

Composition of the steps of Lemma 5.5:
* general clause: `section5_uniform_holder_general_of_inputs_of_steps` applied to the thin step
  `section5_uh_general_thin` (from the general thin plus-phase estimate) and the face step `section5_uh_face_of_thin`;
* symmetric clauses: `section5_uniform_holder_symmetric_of_inputs_of_steps` applied to the symmetric thin step
  `section5_uh_symmetric_thin` (from the symmetric thin plus-phase estimate) and the symmetric face step
  `section5_uh_symface_of_thin`;
* `section5_uniform_holder_of_split` reassembles the statement of `Section5.section5_uniform_holder`.
The seven premises (the reduced decay estimate, the local estimates of Section 3, the inclusion Hölder estimate and
the local regularity estimate of Section 2, Gilbarg–Trudinger Theorem 8.11, the thick-gap plus-phase estimate and the
fixed-exponent Neumann estimate) remain hypotheses. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- General clause of Lemma 5.5 from the seven premises. -/
theorem section5_uniform_holder_general_of_inputs : section5_uniform_holder_general_of_inputs_statement :=
  section5_uniform_holder_general_of_inputs_of_steps section5_uh_general_thin
    (section5_uh_face_of_thin section5_uh_general_thin)

/-- Symmetric clauses of Lemma 5.5 from the six symmetric premises. -/
theorem section5_uniform_holder_symmetric_of_inputs : section5_uniform_holder_symmetric_of_inputs_statement :=
  section5_uniform_holder_symmetric_of_inputs_of_steps section5_uh_symmetric_thin
    (section5_uh_symface_of_thin section5_uh_symmetric_thin)

/-- Lemma 5.5 (the type of `Section5.section5_uniform_holder`) from the seven premises. -/
theorem section5_uniform_holder_of_inputs
    (hT51 : section5_reduced_decay_statement) (hS3 : section3_local_estimates_statement)
    (hTi : section2_inclusion_holder_statement) (hTl : section2_local_regularity_statement)
    (hGT811 : Internal.section5_a01_gt811_smooth_statement) (hN6 : thick_gap_plus_phase_statement)
    (hH06 : inclusion_neumann_c1beta_statement) : section5_uniform_holder_statement :=
  section5_uniform_holder_of_split
    (section5_uniform_holder_general_of_inputs hT51 hS3 hTi hTl hGT811 hN6 hH06)
    (section5_uniform_holder_symmetric_of_inputs hT51 hS3 hTi hTl hN6 hH06).1
    (section5_uniform_holder_symmetric_of_inputs hT51 hS3 hTi hTl hN6 hH06).2

end PaperFormalization.Internal
