module

public import PaperFormalization.Frozen.Section3HolderSeminorm

set_option autoImplicit false

public section

open scoped NNReal ENNReal BigOperators

namespace PaperFormalization.Internal

theorem section2_holder_mean_invariance : ∀
    (n : ℕ) (β : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ),
  Section3.section3HolderSeminorm β S (fun x => v x + c) =
    Section3.section3HolderSeminorm β S v := by
  intro n β S v c
  have hshift (C : ℝ≥0) :
      HolderWith C β (fun x : S => v x + c) ↔ HolderWith C β (fun x : S => v x) := by
    constructor <;> intro h x y <;> simpa [edist_dist, dist_eq_norm] using h x y
  change eHolderNorm β (fun x : S => v x + c) = eHolderNorm β (fun x : S => v x)
  unfold eHolderNorm
  apply le_antisymm
  · apply le_iInf
    intro C
    apply le_iInf
    intro hC
    exact iInf₂_le C ((hshift C).2 hC)
  · apply le_iInf
    intro C
    apply le_iInf
    intro hC
    exact iInf₂_le C ((hshift C).1 hC)

end PaperFormalization.Internal

end
