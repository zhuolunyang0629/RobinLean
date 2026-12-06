module

public import PaperFormalization.Frozen.Section2BoundaryTrace

/-!
# Section 2 boundary-trace characterization: proof provider

Proof of the characterization `PaperFormalization.Section2.boundary_trace_characterization`
from the uniqueness part of the proved trace theorem and `Classical.choose_spec`.
-/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ContDiff
open PaperFormalization.Section2

namespace PaperFormalization.Providers

theorem boundary_trace_characterization_result
    (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω) :
    let σ : Measure (EuclideanSpace ℝ (Fin n)) := ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    ∀ T : ↥(Sobolev.h1_subspace Ω) →L[ℝ] Lp ℝ 2 σ,
      (
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ u : ↥(Sobolev.h1_subspace Ω),
          (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f →
          (T u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ] f
      ) ↔ T = boundary_trace n hn Ω hΩ_bounded hΩ_lipschitz := by
  let h := PaperFormalization.exists_unique_boundary_trace n hn Ω hΩ_bounded hΩ_lipschitz
  intro σ
  intro T
  constructor
  · intro hT
    exact h.unique hT (Classical.choose_spec h.exists)
  · intro hT
    rw [hT]
    exact Classical.choose_spec h.exists

end PaperFormalization.Providers

end
