module

public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Uniform C¹,β graph radius and bound -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Section2

def section2_c1beta_boundary_character {n : ℕ} (β : ℝ≥0)
    (r M : ℝ) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 < r ∧ 0 < M ∧
  ∀ x ∈ frontier (W : Set (EuclideanSpace ℝ (Fin n))),
    ∃ Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
        f 0 = 0 ∧ ContDiffOn ℝ 1 f (Metric.ball 0 r) ∧
        (Section3.section3SupNorm (Metric.ball 0 r) f +
          Section3.section3SupNorm (Metric.ball 0 r) (fderiv ℝ f) +
          Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ f) ≤
            ENNReal.ofReal M) ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r → |t| < r →
          (x + Q.symm (WithLp.toLp 2 (y, t)) ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔ f y < t)

end PaperFormalization.Section2

end
