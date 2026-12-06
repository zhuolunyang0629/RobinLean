module

public import PaperFormalization.Internal.Section7MainSetupA
public import PaperFormalization.Internal.Section7MainSetupLemma56
public import PaperFormalization.Internal.Section7MainSetupLemma55
public import PaperFormalization.Internal.Section7MainSetupGnb

/-! # Theorem 1.2, setup core: assembly

`section7_t7_setup_core_of_nodes: t7_setup_core_of_nodes_statement`: the composition
`section7_t7_setup_core_of_remaining_parts` applied to the proved parts (Lemma 5.6, Lemma 5.5 and the Hölder bound of the normalized datum).
The arrow `t7_setup_core_of_nodes_statement` (the unit-configuration geometry, the face estimate ⇒ `t7_setup_core_statement`) is the contract
itself; no separate link is needed. -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- The setup core: the unit-configuration geometry and the face estimate ⇒ the core setup (Lemma 5.6, Lemma 5.5, the Section 2 inclusion Hölder estimate (`section2_inclusion_holder_statement`), Lemma 7.3 as premises). -/
theorem section7_t7_setup_core_of_nodes : t7_setup_core_of_nodes_statement :=
  section7_t7_setup_core_of_remaining_parts section7_t7_setupA_l56 section7_t7_setupA_l55
    section7_t7_setupA_gnew

end PaperFormalization.Internal

end
