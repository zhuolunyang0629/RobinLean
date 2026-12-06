module

public import PaperFormalization.Frozen.GTC1AlphaNorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
Gilbarg-Trudinger, Springer Classics 2001, pp. 52-53, interior C1,alpha(Omega)
for 0 < alpha <= 1: C1 functions whose first partial derivatives are locally
Holder continuous. The norm is (4.5)-(4.6) on compact subsets of Omega.
-/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Holder

/-- GT, pp. 52-53: 0 < alpha <= 1, interior C1 regularity, and finite
componentwise C1,alpha norm on each compact subset. -/
def gt_interior_c1_alpha {n : ℕ}
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (α : NNReal)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  open scoped ContDiff ENNReal in
  0 < α ∧ α ≤ 1 ∧
  ContDiffOn ℝ 1 u (W : Set (EuclideanSpace ℝ (Fin n))) ∧
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
    K ⊆ (W : Set (EuclideanSpace ℝ (Fin n))) →
    ∃ h : ∀ x ∈ K, DifferentiableAt ℝ u x, gt_c1_alpha_norm K α ⟨u, h⟩ < ⊤

end PaperFormalization.Holder

end
