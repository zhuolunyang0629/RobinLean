module

public import PaperFormalization.Internal.Section6ReducedStatement
public import PaperFormalization.Internal.Section6ReducedDecay
public import PaperFormalization.Internal.Section6ZeroMode

/-! # Proposition 6.2 (gap-controlled form), closed by Lemma 6.1 `section6_zero_mode_2d`.
-/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- Candidate Proposition 6.2 (gap-controlled form), input-free. -/
theorem section6_reduced_decay_2d_gap_controlled : section6_reduced_decay_2d_gap_controlled_statement :=
  section6_reduced_decay_2d_of_l61 section6_zero_mode_2d

end PaperFormalization.Internal

end
