module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Statement: frame normalisation (proof-free proposition)
-/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- Frame normalisation: a product frame `WithLp 2 (ℝ^{n-1} × ℝ)` is carried onto a coordinate frame
of `ℝ^n` whose distinguished coordinate `j` is the normal variable and whose coordinate projection `P_j`
kills exactly the normal variable. -/
def gt836_frame_statement : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∃ (j : Fin n) (K : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
    (∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t) ∧
    (∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ),
      (WithLp.toLp 2 (fun i => if i = j then 0 else K (WithLp.toLp 2 (y, t)) i) :
          EuclideanSpace ℝ (Fin n)) = K (WithLp.toLp 2 (y, 0)))

end PaperFormalization.Internal
