module

public import PaperFormalization.Frozen.Section2BoundaryTrace
import PaperFormalization.Providers.Section2BoundaryTraceCharacterization

/-! # Full characterization and uniqueness -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ContDiff

namespace PaperFormalization.Section2

theorem boundary_trace_characterization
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
      ) ↔ T = boundary_trace n hn Ω hΩ_bounded hΩ_lipschitz := by exact Providers.boundary_trace_characterization_result n hn Ω hΩ_bounded hΩ_lipschitz

end PaperFormalization.Section2

end
