module

public import PaperFormalization.Frozen.TraceExistence

/-! # Chosen boundary trace -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace PaperFormalization.Section2

noncomputable def boundary_trace
    (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω) :
    ↥(Sobolev.h1_subspace Ω) →L[ℝ] Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))) :=
  Classical.choose
    (PaperFormalization.exists_unique_boundary_trace
      n hn Ω hΩ_bounded hΩ_lipschitz).exists

end PaperFormalization.Section2

end
