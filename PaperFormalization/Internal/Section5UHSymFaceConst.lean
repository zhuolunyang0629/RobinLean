module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-! # Face step of Lemma 5.5, symmetric clauses: positivity of the face constant

The face constant of `section5_uh_face_glue` is `1 + max (2·CT·(1+L)·ρ^(1-β) + Cn·(1+L)^β) (2/ρ^β)`. -/

set_option autoImplicit false

public section

open scoped NNReal

namespace PaperFormalization.Internal

/-- Positivity of the face constant. -/
theorem section5_uh_symface_const_pos {ρ L CT Cn : ℝ} (β : ℝ≥0) (hρ : 0 < ρ) :
    0 < 1 + max (2 * CT * (1 + L) * ρ ^ (1 - (β : ℝ)) + Cn * (1 + L) ^ (β : ℝ)) (2 / ρ ^ (β : ℝ)) := by
  have h2 : 0 < 2 / ρ ^ (β : ℝ) := div_pos two_pos (Real.rpow_pos_of_pos hρ _)
  have h3 := le_max_right (2 * CT * (1 + L) * ρ ^ (1 - (β : ℝ)) + Cn * (1 + L) ^ (β : ℝ))
    (2 / ρ ^ (β : ℝ))
  linarith

end PaperFormalization.Internal

end
