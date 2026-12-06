module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-!
# H¹ membership on Euclidean open sets

A real function belongs to H¹ on an open domain when it and a weak gradient
are square integrable with respect to volume restricted to that domain.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace PaperFormalization.Sobolev

/-- H¹ membership of a real ambient representative on the open set `Ω`. -/
def mem_h1_on {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
  ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
    MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    has_weak_gradient_on Ω f g

end PaperFormalization.Sobolev

end
