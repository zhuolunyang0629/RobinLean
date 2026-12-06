module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Local C¹,¹ graph boundaries

Near each boundary point, orthonormal coordinates identify the open set
with the strict epigraph of a C¹ function whose derivative is Lipschitz
on the tangential ball of an open cylinder.
-/

set_option autoImplicit false

@[expose] public section

open scoped NNReal

namespace PaperFormalization.Geometry

/-- The boundary of an open Euclidean set is locally a C¹ graph with
Lipschitz derivative, with the set on the upper side in orthonormal coordinates. -/
def has_c11_boundary {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
    ∃ r : ℝ, 0 < r ∧
      ∃ Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ]
          WithLp 2 (EuclideanSpace ℝ (Fin (d - 1)) × ℝ),
        ∃ φ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ,
          φ 0 = 0 ∧
          ContDiffOn ℝ 1 φ (Metric.ball 0 r) ∧
          ∃ K : ℝ≥0,
            LipschitzOnWith K (fderiv ℝ φ) (Metric.ball 0 r) ∧
            ∀ (y : EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ),
              ‖y‖ < r → |t| < r →
                (x + Q.symm (WithLp.toLp 2 (y, t)) ∈
                    (Ω : Set (EuclideanSpace ℝ (Fin d))) ↔ φ y < t)

end PaperFormalization.Geometry

end
