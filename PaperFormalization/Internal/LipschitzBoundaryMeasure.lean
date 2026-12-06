module

public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import PaperFormalization.Internal.CompactBoundaryChart
import PaperFormalization.Internal.GraphMeasure
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Finite surface measure of bounded Lipschitz boundaries

Finite-measure graph patches are neighborhoods within the compact frontier.
Compactness therefore gives finite normalized boundary measure, and continuous
real functions on that frontier belong to every corresponding Lp class.
-/

set_option autoImplicit false

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology

namespace PaperFormalization.Internal

/-- The frontier of a bounded open Euclidean set satisfying the adopted Lipschitz
boundary predicate has finite normalized Hausdorff measure in codimension one. -/
theorem euclideanHausdorffMeasure_frontier_lt_top_of_has_lipschitz_boundary
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hbounded : Bornology.IsBounded
      (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hboundary : PaperFormalization.Geometry.has_lipschitz_boundary Ω) :
    (MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) :
      MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) < ⊤ := by
  have hcompact : IsCompact (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hbounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  apply hcompact.measure_lt_top_of_nhdsWithin
  intro x hx
  obtain ⟨r, hr, Q, φ, hφ0, K, hφ, hchart⟩ := hboundary x hx
  obtain ⟨ρ, hρ, hρr, -, -, -, hcover⟩ :=
    exists_compact_boundary_graph_patch x Q hr hφ0 hφ hchart
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) ρ ⊆
      Metric.ball 0 r := by
    intro y hy
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hρr)
  refine ⟨(fun y ↦ x + Q.symm (WithLp.toLp 2 (y, φ y))) '' Metric.closedBall 0 ρ, ?_, ?_⟩
  · exact Filter.mem_of_superset
      (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hρ)) hcover
  · exact euclideanHausdorffMeasure_graph_image_lt_top_of_isBounded (n - 1) x Q
      (hφ.mono hsub) Metric.isBounded_closedBall

/-- A real function continuous on a bounded Lipschitz boundary belongs to every Lp
class for the normalized surface measure restricted to that boundary. -/
theorem memLp_frontier_of_continuousOn
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hbounded : Bornology.IsBounded
      (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hboundary : PaperFormalization.Geometry.has_lipschitz_boundary Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (p : ℝ≥0∞) :
    MeasureTheory.MemLp f p
      ((MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) :
        MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))) := by
  have hcompact : IsCompact (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hbounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let : IsFiniteMeasure
      ((euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))) :=
    isFiniteMeasure_restrict.mpr
      (euclideanHausdorffMeasure_frontier_lt_top_of_has_lipschitz_boundary hbounded hboundary).ne
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hf
  exact MemLp.of_bound
    (hf.aestronglyMeasurable_of_isCompact hcompact isClosed_frontier.measurableSet) C
    ((ae_restrict_mem isClosed_frontier.measurableSet).mono fun z hz => hC z hz)

end PaperFormalization.Internal

end
