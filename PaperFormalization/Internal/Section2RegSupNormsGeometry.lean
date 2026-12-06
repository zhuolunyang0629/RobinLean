module

public import PaperFormalization.Internal.Section2RegSupNorms

import PaperFormalization.Internal.GraphMeasure
import PaperFormalization.Internal.CompactBoundaryChart
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-!
# Section 2 boundary volume and phase supremum bounds

Lipschitz interfaces have zero ambient volume, and joining two phasewise
essential-supremum bounds preserves their common bound.
-/

set_option autoImplicit false

public section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal Topology
open PaperFormalization

namespace PaperFormalization.Internal


/-- A Lipschitz boundary has zero ambient volume in dimension at least two. -/
private theorem section2_frontier_volume_zero
    {n : ℕ} (hn : 2 ≤ n) {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hW : Geometry.has_lipschitz_boundary W) :
    volume (frontier (W : Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
  apply measure_null_of_locally_null
  intro x hx
  obtain ⟨r, hr, Q, φ, hφ0, K, hφ, hchart⟩ := hW x hx
  obtain ⟨ρ, hρ, hρr, _, _, _, hcover⟩ :=
    exists_compact_boundary_graph_patch x Q hr hφ0 hφ hchart
  have hclosedSub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) ρ ⊆ Metric.ball 0 r := by
    intro y hy
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hρr)
  let graph : Set (EuclideanSpace ℝ (Fin n)) :=
    (fun y : EuclideanSpace ℝ (Fin (n - 1)) => x + Q.symm (WithLp.toLp 2 (y, φ y))) ''
      Metric.closedBall 0 ρ
  have hgraphfinite :
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))) graph < ⊤ := by
    apply euclideanHausdorffMeasure_graph_image_lt_top_of_isBounded (n - 1) x Q
      (hφ.mono hclosedSub)
    exact Metric.isBounded_closedBall
  have hz := Measure.euclideanHausdorffMeasure_zero_or_top
    (X := EuclideanSpace ℝ (Fin n)) (d₁ := n - 1) (d₂ := n)
    (Nat.sub_lt (lt_of_lt_of_le (by decide : 0 < 2) hn) Nat.one_pos) graph
  have hgraphzero : volume graph = 0 := by
    rcases hz with hz | hz
    · simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using hz
    · exact False.elim (hgraphfinite.ne hz)
  refine ⟨frontier (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x ρ,
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hρ), ?_⟩
  apply measure_mono_null ?_ hgraphzero
  exact hcover

/-- The union of two Lipschitz interfaces has zero ambient volume. -/
theorem section2_interface_volume_zero : ∀
    (n : ℕ), 2 ≤ n → ∀ (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  (∀ i, Geometry.has_lipschitz_boundary (D i)) →
  volume (frontier (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ frontier (D 1 : Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
  intro n hn D hD
  have h0 : volume (frontier (D 0 : Set (EuclideanSpace ℝ (Fin n)))) = 0 :=
    section2_frontier_volume_zero hn (hD 0)
  have h1 : volume (frontier (D 1 : Set (EuclideanSpace ℝ (Fin n)))) = 0 :=
    section2_frontier_volume_zero hn (hD 1)
  exact measure_union_null h0 h1

end PaperFormalization.Internal
