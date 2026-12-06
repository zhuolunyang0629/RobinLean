module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.HolderNorm

/-! # Local C¹,β graph boundary -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Section2

def section2_has_c1beta_boundary {n : ℕ} (β : ℝ≥0) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ frontier (W : Set (EuclideanSpace ℝ (Fin n))), ∃ r : ℝ, 0 < r ∧
    ∃ Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
        f 0 = 0 ∧ ContDiffOn ℝ 1 f (Metric.ball 0 r) ∧
        MemHolder β (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r => fderiv ℝ f y) ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r → |t| < r →
          (x + Q.symm (WithLp.toLp 2 (y, t)) ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔ f y < t)

end PaperFormalization.Section2

end
