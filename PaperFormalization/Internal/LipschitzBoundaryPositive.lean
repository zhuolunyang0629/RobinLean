module

public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.Geometry.Euclidean.Volume.Measure
import PaperFormalization.Internal.CompactBoundaryChart
import PaperFormalization.Internal.GraphParametrization
import PaperFormalization.Internal.GraphMeasure
import PaperFormalization.Internal.HausdorffLipschitz
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Positive surface measure near Lipschitz boundary points

Every ambient ball about a point of an adopted Lipschitz boundary contains a
boundary graph patch of positive normalized codimension-one Hausdorff measure.
-/

set_option autoImplicit false

public section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

theorem euclideanHausdorffMeasure_frontier_inter_ball_pos
    {n : ℕ} (hn : 2 ≤ n) {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_lipschitz : PaperFormalization.Geometry.has_lipschitz_boundary Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {r : ℝ} (hr : 0 < r) :
    0 < (MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) :
        MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x r) := by
  obtain ⟨R, hR, Q, φ, hφ0, K, hφ, hchart⟩ := hΩ_lipschitz x hx
  obtain ⟨ρ, hρ, hρR, hheight, _, hpatch, _⟩ :=
    exists_compact_boundary_graph_patch x Q hR hφ0 hφ hchart
  let C : ℝ≥0 := (2 : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal * max 1 K
  have hC : 0 < (C : ℝ) := by positivity
  have hCplus : 0 < (C : ℝ) + 1 := by positivity
  obtain ⟨s, hs, hsmin⟩ := exists_between
    (lt_min hρ (div_pos hr hCplus))
  have hsρ : s < ρ := (lt_min_iff.mp hsmin).1
  have hsr : s < r / ((C : ℝ) + 1) := (lt_min_iff.mp hsmin).2
  have hCs : (C : ℝ) * s < r := by
    calc
      (C : ℝ) * s ≤ ((C : ℝ) + 1) * s := by
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) hs.le
      _ = s * ((C : ℝ) + 1) := by ring
      _ < r := (lt_div_iff₀ hCplus).mp hsr
  have hclosedSubR : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) s ⊆
      Metric.ball 0 R := by
    intro y hy
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt
      (lt_trans hsρ hρR))
  have hclosedSubρ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) s ⊆
      Metric.closedBall 0 ρ := by
    intro y hy
    exact mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans hsρ.le)
  let g : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ x + Q.symm (WithLp.toLp 2 (y, φ y))
  have hglip : LipschitzOnWith C g (Metric.ball 0 R) := by
    simpa only [C] using lipschitzOnWith_graph_parametrization x Q hφ
  have hg0 : g 0 = x := by simp [g, hφ0]
  have hgdist (y : EuclideanSpace ℝ (Fin (n - 1)))
      (hy : y ∈ Metric.closedBall 0 s) : dist (g y) x < r := by
    have hle : dist (g y) (g 0) ≤ (C : ℝ) * dist y 0 :=
      hglip.dist_le_mul y (hclosedSubR hy) 0 (Metric.mem_ball_self hR)
    calc
      dist (g y) x = dist (g y) (g 0) := by rw [hg0]
      _ ≤ (C : ℝ) * dist y 0 := hle
      _ ≤ (C : ℝ) * s := by
        exact mul_le_mul_of_nonneg_left
          (by simpa [dist_eq_norm] using (mem_closedBall_zero_iff.mp hy)) C.coe_nonneg
      _ < r := hCs
  let P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - 1)) :=
    fun z ↦ (Q (z - x)).fst
  have hPlip : LipschitzWith 1 P := by
    intro z w
    change edist (P z) (P w) ≤ (1 : ℝ≥0∞) * edist z w
    rw [one_mul]
    calc
      edist (P z) (P w) =
          edist ((Q (z - x)).fst) ((Q (w - x)).fst) := rfl
      _ ≤ edist (Q (z - x)) (Q (w - x)) := WithLp.edist_fst_le _ _
      _ = edist (z - x) (w - x) := Q.edist_map _ _
      _ = edist z w := by
        calc
          edist (z - x) (w - x) = edist ((-x) + z) ((-x) + w) := by
            congr 1 <;> abel
          _ = edist z w := (isometry_add_left (-x)) z w
  have hPg (y : EuclideanSpace ℝ (Fin (n - 1))) : P (g y) = y := by
    simp [P, g]
  have himage : P '' (g '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) s) =
      Metric.closedBall 0 s := by
    ext y
    constructor
    · rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩
      simpa [hPg] using hu
    · intro hy
      exact ⟨g y, ⟨y, hy, rfl⟩, hPg y⟩
  have himageMeasure :
      (MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) :
        MeasureTheory.Measure (EuclideanSpace ℝ (Fin (n - 1))))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) s) ≤
      (MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) :
        MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))
        (g '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) s) := by
    calc
      _ = (euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin (n - 1))))
          (P '' (g '' Metric.closedBall 0 s)) := by rw [himage]
      _ ≤ (1 : ℝ≥0∞) ^ (n - 1) *
          (euclideanHausdorffMeasure (n - 1) :
            Measure (EuclideanSpace ℝ (Fin n))) (g '' Metric.closedBall 0 s) :=
        euclideanHausdorffMeasure_image_le_of_lipschitzOnWith (n - 1)
          hPlip.lipschitzOnWith
      _ = _ := by simp
  have hballpos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) s) :=
    (Metric.measure_ball_pos volume 0 hs).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hpatchpos : 0 <
      (euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n)))
        (g '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) s) := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at himageMeasure
    exact hballpos.trans_le himageMeasure
  have hpatchsubset :
      g '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) s ⊆
        frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x r := by
    rintro z ⟨y, hy, rfl⟩
    refine ⟨?_, Metric.mem_ball.mpr (hgdist y hy)⟩
    exact hpatch ⟨y, hclosedSubρ hy, rfl⟩
  exact hpatchpos.trans_le (measure_mono hpatchsubset)

end PaperFormalization.Internal

end
