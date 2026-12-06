module

public import PaperFormalization.Internal.GT836InteriorStatements
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! # GT 8.36: the GT distance between concentric balls

`dist(B(c, r), ∂B(c, 2r) \ ∅) = r` as the GT `edist` infimum, in every dimension `n ≥ 1`
(generalises the existing `n = 2` witness `gt836_two_ball_frontier_distance`). -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- Lower bound: points of `B(c, r)` are at distance `≥ r` from the sphere `∂B(c, 2r)`. -/
theorem gt836_ball_distance_le {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball c r)
    (hy : y ∈ frontier (Metric.ball c (2 * r))) : r ≤ dist x y := by
  have hy' : dist y c = 2 * r := Metric.frontier_ball_subset_sphere hy
  have hx' : dist x c < r := hx
  have htri := dist_triangle y x c
  rw [dist_comm y x] at htri
  linarith

/-- The GT distance from `B(c, r)` to `∂B(c, 2r) \ ∅` is exactly `r` (`1 ≤ n`). -/
theorem gt836_ball_distance : GT836V12.gt836_ball_distance_statement := by
  intro n hn c r hr
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let boundary : Set (EuclideanSpace ℝ (Fin n)) :=
    frontier (Metric.ball c (2 * r)) \ (∅ : Set (EuclideanSpace ℝ (Fin n)))
  have hpt (t : ℝ) : dist (c + t • e) c = |t| := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs]
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add ?_
    intro ε hε _
    have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
    let δ : ℝ := min ((ε : ℝ) / 2) (r / 2)
    have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδr : δ ≤ r / 2 := min_le_right _ _
    have hδε : δ < (ε : ℝ) := (min_le_left _ _).trans_lt (by linarith)
    let x : EuclideanSpace ℝ (Fin n) := c + (r - δ) • e
    let y : EuclideanSpace ℝ (Fin n) := c + (2 * r) • e
    have hx : x ∈ Metric.ball c r := by
      change dist x c < r
      rw [hpt, abs_of_pos (by linarith)]
      linarith
    have hyfront : y ∈ frontier (Metric.ball c (2 * r)) := by
      rw [frontier_ball c (by positivity : (2 * r) ≠ 0)]
      change dist y c = 2 * r
      rw [hpt, abs_of_pos (by positivity)]
    have hxy : dist x y = r + δ := by
      rw [dist_eq_norm]
      have hvec : x - y = (-(r + δ)) • e := by
        simp only [x, y, add_sub_add_left_eq_sub, ← sub_smul]
        congr 1
        ring
      rw [hvec, norm_smul, he, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    have hed : edist x y = ENNReal.ofReal (r + δ) := by rw [edist_dist, hxy]
    let yB : ↥boundary := ⟨y, ⟨hyfront, Set.notMem_empty y⟩⟩
    calc
      (⨅ p : Metric.ball c r, ⨅ q : ↥boundary, edist (p : EuclideanSpace ℝ (Fin n)) q) ≤
          ⨅ q : ↥boundary, edist x q :=
        iInf_le (fun p : Metric.ball c r =>
          ⨅ q : ↥boundary, edist (p : EuclideanSpace ℝ (Fin n)) q) ⟨x, hx⟩
      _ ≤ edist x yB := iInf_le (fun q : ↥boundary => edist x q) yB
      _ = ENNReal.ofReal (r + δ) := hed
      _ ≤ ENNReal.ofReal (r + (ε : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal r + ε := by
        rw [ENNReal.ofReal_add hr.le hεR.le, ENNReal.ofReal_coe_nnreal]
  · refine le_iInf fun x => le_iInf fun y => ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (gt836_ball_distance_le c r x y x.2 y.2.1)

end PaperFormalization.Internal

end
