module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
Evans, Partial Differential Equations, second edition, AMS 2010, first printing,
Appendix C.1, p. 710, under the orthogonal reading of reorienting axes. Evans
defines the notion for bounded open U. On unbounded opens this predicate
extends that definition; each use in this development retains boundedness.
-/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Geometry

/-- Evans, Appendix C.1, p. 710: ball/global-graph C1 boundary under the orthogonal
reading. Evans defines this for bounded open sets; on unbounded opens this is an extension. -/
def evans_c1_boundary {n : ℕ}
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Prop :=
  open scoped ContDiff in
  ∀ x ∈ frontier (W : Set (EuclideanSpace ℝ (Fin n))),
    ∃ r : ℝ, 0 < r ∧
    ∃ Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
    ∃ γ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      ContDiff ℝ 1 γ ∧
      (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x r =
        {z | z ∈ Metric.ball x r ∧ γ (Q z).ofLp.1 < (Q z).ofLp.2}

end PaperFormalization.Geometry

end
