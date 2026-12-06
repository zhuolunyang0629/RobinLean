module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.HolderNorm

/-!
Gilbarg-Trudinger, Springer Classics 2001, p. 53, (4.5)-(4.6),
k = 1, scalar componentwise norm on functions differentiable at every point
of the measured set. The guarded carrier prevents total fderiv junk values.
The value is extended nonnegative real; space membership requires finiteness.
-/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Holder

/-- GT's scalar C1,alpha quantity: value sup, maximum partial-derivative sup,
and maximum partial-derivative Holder seminorm. -/
noncomputable def gt_c1_alpha_norm {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (α : NNReal)
    (u : {f : EuclideanSpace ℝ (Fin n) → ℝ //
      ∀ x ∈ S, DifferentiableAt ℝ f x}) : ENNReal :=
  open scoped ENNReal in
  (⨆ x : S, ENNReal.ofReal |u.1 x|) +
    (⨆ i : Fin n, ⨆ x : S,
      ENNReal.ofReal |(fderiv ℝ u.1 x) (PiLp.single 2 i (1 : ℝ))|) +
    (⨆ i : Fin n, eHolderNorm α
      (fun x : S => (fderiv ℝ u.1 x) (PiLp.single 2 i (1 : ℝ))))

end PaperFormalization.Holder

end
