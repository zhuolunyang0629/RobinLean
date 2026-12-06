module

public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Top and bottom graph faces -/

set_option autoImplicit false

@[expose] public section


namespace PaperFormalization.Section3

def section3Graph {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (i : Fin 2) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖(Q (x - a)).fst‖ < R ∧
    (Q (x - a)).snd =
      (if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst}

end PaperFormalization.Section3

end
