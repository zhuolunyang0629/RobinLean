module

public import PaperFormalization.Frozen.Section2BoundaryTrace

/-! # H¹/² boundary membership as the trace range -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace PaperFormalization.Section2

def mem_hhalf_boundary
    (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))))) : Prop :=
  ∃ w : ↥(Sobolev.h1_subspace Ω),
    boundary_trace n hn Ω hΩ_bounded hΩ_lipschitz w = φ

end PaperFormalization.Section2

end
