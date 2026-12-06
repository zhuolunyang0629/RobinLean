module

public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Clipped local gap patches -/

set_option autoImplicit false

@[expose] public section


namespace PaperFormalization.Section3

def section3GapSet {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ U | ‖(Q (x - a)).fst‖ < R ∧
    -ε / 2 + h 1 (Q (x - a)).fst < (Q (x - a)).snd ∧
    (Q (x - a)).snd < ε / 2 + h 0 (Q (x - a)).fst ∧
    ‖(Q (x - a)).fst - ξ‖ < s}

end PaperFormalization.Section3

end
