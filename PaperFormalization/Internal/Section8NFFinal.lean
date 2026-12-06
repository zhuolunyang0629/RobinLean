module

public import PaperFormalization.Internal.Section8NFAssembly
public import PaperFormalization.Internal.Section8NFC1Tests
public import PaperFormalization.Internal.Section8NFFaces

/-! # Section 8, the Neumann form identity: the variable Neumann form, unconditional

`s8_neumann_form : s8_neumann_form_statement` from the composition
`s8_neumann_form_of_nodes` and the proved sub-contracts `s8_nf_c1_tests` and `s8_nf_faces`. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

open PaperFormalization.Internal.A52

/-- The Neumann form identity. The pulled-back variable zero-flux (Neumann-form) equation on the base slab. -/
theorem s8_neumann_form : s8_neumann_form_statement :=
  s8_neumann_form_of_nodes s8_nf_c1_tests s8_nf_faces

end PaperFormalization.Internal

end
