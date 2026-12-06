module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Lieberman 1987, journal reprint, p. 97, alpha-increasing.
This defines the printed quotient condition with its full exponent range;
the beta = 1 remark additionally requires alpha < 1.
-/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Holder

/-- The printed alpha-increasing condition; the quotient is non-increasing. -/
def lieberman_alpha_increasing (a : ℝ) (ζ : ℝ → ℝ) : Prop :=
  0 < a ∧ a ≤ 1 ∧
  ∀ t s : ℝ, 0 < t → t ≤ s → ζ s / s ^ a ≤ ζ t / t ^ a

end PaperFormalization.Holder

end
