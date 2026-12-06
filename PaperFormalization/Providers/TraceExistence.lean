module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Bounded
import PaperFormalization.Internal.H1SmoothDensity
import PaperFormalization.Internal.TraceAssemblyOfDense

/-!
# Existence and uniqueness of the boundary trace

The dense smooth H¹ realization supplies the trace assembly theorem with its
scalar representative identity and dense range.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff

public section

namespace PaperFormalization.Providers

theorem boundary_trace_result
    (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω) :
    let σ : Measure (EuclideanSpace ℝ (Fin n)) :=
      (MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
    ∃! T : ↥(Sobolev.h1_subspace Ω) →L[ℝ] Lp ℝ 2 σ,
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ u : ↥(Sobolev.h1_subspace Ω),
          (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f →
          (T u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ] f := by
  exact (Internal.exists_denseRange_linearMap_testFunction_h1_subspace
    hΩ_bounded hΩ_lipschitz).elim fun e he ↦
      Internal.exists_unique_boundary_trace_of_denseRange n Ω hΩ_bounded hΩ_lipschitz
        e (fun φ ↦ (he.1 φ).1) he.2.2

end PaperFormalization.Providers

end
