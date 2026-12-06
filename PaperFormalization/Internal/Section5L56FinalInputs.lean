module

public import PaperFormalization.Internal.Section5L56Statements3
public import PaperFormalization.Internal.Section5L56Statements4
public import PaperFormalization.Internal.Section5L56Statements5
public import PaperFormalization.Internal.Section5UHStatementsFinal
public import PaperFormalization.Internal.Section5UHStatementsFinalInside
public import PaperFormalization.Internal.Section5UHFinalInclusionRep
public import PaperFormalization.Internal.Section5L56Local
public import PaperFormalization.Internal.Section5L56Forcing
public import PaperFormalization.Internal.Section5L56Final

/-! # Lemma 5.6: the physical and normalized reductions, with the face data and trace as hypotheses

`section5_physical_reduction_of_inputs_of_parts` is the physical reduction
(`section5_physical_reduction_of_inputs_statement`) from the face data and the face-trace clause, taken
as hypotheses, with the inclusion representative `section5_uh_final_inclusion_rep`, the local package
`section5_l56_local_package` and the forcing package `section5_l56_forcing_package` plugged into
`section5_physical_reduction_of_nodes`. `section5_normalized_reduction_of_inputs_of_parts` is the
normalized reduction (`section5_normalized_reduction_of_inputs_statement`), the physical one at `μ = 1`,
with the normalization step also a hypothesis. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The physical reduction from the face data and the face-trace clause (all other ingredients
plugged in). -/
theorem section5_physical_reduction_of_inputs_of_parts
    (hG : section5_l56_face_data_statement) (hL5 : section5_l56_face_trace_statement) :
    section5_physical_reduction_of_inputs_statement := fun hT55 hTi =>
  section5_physical_reduction_of_nodes section5_uh_final_inclusion_rep hG hL5
    section5_l56_local_package section5_l56_forcing_package hT55 hTi

/-- The normalized reduction: the physical one composed with the normalization step, from the face
data, the face-trace clause and the normalization step. -/
theorem section5_normalized_reduction_of_inputs_of_parts
    (hG : section5_l56_face_data_statement) (hL5 : section5_l56_face_trace_statement)
    (hL8 : section5_l56_normalized_of_physical_statement) :
    section5_normalized_reduction_of_inputs_statement := fun hT55 hTi =>
  hL8 (section5_physical_reduction_of_inputs_of_parts hG hL5 hT55 hTi)

end PaperFormalization.Internal

end
