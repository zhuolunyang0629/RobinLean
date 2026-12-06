module

public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm

/-! # Scalar Hölder norm -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal

namespace PaperFormalization.Section3

noncomputable def section3HolderNorm {d : ℕ} (β : ℝ≥0)
    (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  section3SupNorm S f + section3HolderSeminorm β S f

end PaperFormalization.Section3

end
