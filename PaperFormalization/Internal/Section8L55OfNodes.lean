module

public import PaperFormalization.Internal.Section8L55OfSteps
public import PaperFormalization.Internal.Section8L55Thin
public import PaperFormalization.Internal.Section8L55FaceOfThin
public import PaperFormalization.Internal.Section8L55Minus

/-! # The variable Lemma 5.5 (general clause) from its sub-contracts

`section8_uniform_holder_of_nodes : A52.s8_uniform_holder_of_nodes_statement`: the composition
`section8_uniform_holder_of_nodes_of_steps` applied to the three proved steps `section8_l55_thin_of_nodes` (thin gap),
`section8_l55_face_of_thin` (face representative) and `section8_l55_minus_of_nodes` (inclusion phase). The sixteen
sub-contracts and the six inputs stay hypotheses of the contract. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The variable Lemma 5.5 from its sub-contracts. -/
theorem section8_uniform_holder_of_nodes : A52.s8_uniform_holder_of_nodes_statement :=
  section8_uniform_holder_of_nodes_of_steps section8_l55_thin_of_nodes section8_l55_face_of_thin
    section8_l55_minus_of_nodes

end PaperFormalization.Internal

end
