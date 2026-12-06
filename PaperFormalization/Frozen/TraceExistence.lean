module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Bounded
import PaperFormalization.Providers.TraceExistence

/-!
# Existence and uniqueness of the boundary trace

The trace is characterized by agreement with ambient compactly supported
smooth functions, using the adopted H¹ carrier and Euclidean surface measure.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff

public section

namespace PaperFormalization

theorem exists_unique_boundary_trace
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
          (T u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ] f := by exact Providers.boundary_trace_result n hn Ω hΩ_bounded hΩ_lipschitz

end PaperFormalization

end
