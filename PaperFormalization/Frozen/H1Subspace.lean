module

public import PaperFormalization.Frozen.H1Membership
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import PaperFormalization.Internal.H1GraphAlgebra
public import PaperFormalization.Internal.H1GraphClosed

/-!
# The H¹ closed subspace on a Euclidean open domain

The carrier consists of scalar and vector L² classes satisfying the literal
weak-gradient relation. Its inherited norm is the standard H¹ norm.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace PaperFormalization.Sobolev

/-- H¹ as the closed weak-gradient subspace of the Hilbert product of L² spaces. -/
def h1_subspace {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    ClosedSubmodule ℝ (WithLp 2
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ×
       Lp (EuclideanSpace ℝ (Fin d)) 2
         (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :=
  { carrier := {p | has_weak_gradient_on Ω p.fst p.snd}
    zero_mem' := Internal.has_weak_gradient_on_lp_pair_zero
    add_mem' := fun {p q} hp hq =>
      Internal.has_weak_gradient_on_lp_pair_add (p := p) (q := q) hp hq
    smul_mem' := fun c _ hp => Internal.has_weak_gradient_on_lp_pair_smul c hp
    isClosed' := Internal.isClosed_l2_weak_gradient_graph Ω }

end PaperFormalization.Sobolev

end
