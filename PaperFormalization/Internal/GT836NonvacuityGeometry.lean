module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- The distance from the open unit ball to the radius-two frontier is exactly one. -/
theorem gt836_two_ball_frontier_distance :
    (⨅ x : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ⨅ y : ↥(frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) \ (∅ : Set (EuclideanSpace ℝ (Fin 2)))),
        edist (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal 1 := by
  let e : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) 1
  have he : ‖e‖ = 1 := by simp [e]
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add ?_
    intro ε hε hfinite
    have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
    let δ : ℝ := min ((ε : ℝ) / 2) (1 / 4)
    have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδle : δ ≤ 1 / 4 := min_le_right _ _
    have hδε : δ < (ε : ℝ) := by
      have h := min_le_left ((ε : ℝ) / 2) (1 / 4)
      linarith
    have hscale : 0 < 1 - δ := by linarith
    let x : EuclideanSpace ℝ (Fin 2) := (1 - δ) • e
    let y : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e
    have hxnorm : dist x 0 = 1 - δ := by
      simp [x, dist_eq_norm, norm_smul, he, abs_of_pos hscale]
    have hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      change dist x 0 < 1
      rw [hxnorm]
      linarith
    have hynorm : dist y 0 = 2 := by
      dsimp [y]
      rw [dist_eq_norm, sub_zero, norm_smul, he]
      norm_num
    have hycl : y ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) := by
      apply Metric.mem_closure_iff.mpr
      intro η hη
      let ρ : ℝ := min (η / 2) 1
      have hρpos : 0 < ρ := lt_min (by linarith) zero_lt_one
      have hρη : ρ < η := (min_le_left _ _).trans_lt (by linarith)
      have hρscale : 0 < 2 - ρ := by
        have : ρ ≤ 1 := min_le_right _ _
        linarith
      let z : EuclideanSpace ℝ (Fin 2) := (2 - ρ) • e
      have hznorm : dist z 0 = 2 - ρ := by
        simp [z, dist_eq_norm, norm_smul, he, abs_of_pos hρscale]
      have hzball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
        change dist z 0 < 2
        rw [hznorm]
        linarith
      have hzy : dist z y = ρ := by
        have hvec : z - y = (-ρ) • e := by
          dsimp [z, y]
          calc
            (2 - ρ) • e - (2 : ℝ) • e = ((2 - ρ) - 2) • e := (sub_smul _ _ _).symm
            _ = (-ρ) • e := by congr 1 <;> ring
        calc
          dist z y = ‖z - y‖ := dist_eq_norm z y
          _ = ‖(-ρ) • e‖ := by rw [hvec]
          _ = ‖(-ρ : ℝ)‖ * ‖e‖ := norm_smul _ _
          _ = ρ := by
            rw [he, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith : -ρ < 0)]
            ring
      refine ⟨z, hzball, ?_⟩
      rw [dist_comm, hzy]
      exact hρη
    have hyfront : y ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) := by
      rw [Metric.isOpen_ball.frontier_eq]
      refine ⟨hycl, ?_⟩
      change ¬ dist y 0 < 2
      rw [hynorm]
      norm_num
    have hxy : dist x y = 1 + δ := by
      rw [dist_comm]
      have hvec : y - x = (1 + δ) • e := by
        dsimp [y, x]
        calc
          (2 : ℝ) • e - (1 - δ) • e = (2 - (1 - δ)) • e := (sub_smul _ _ _).symm
          _ = (1 + δ) • e := by congr 1 <;> ring
      calc
        dist y x = ‖y - x‖ := dist_eq_norm y x
        _ = ‖(1 + δ) • e‖ := by rw [hvec]
        _ = ‖(1 + δ : ℝ)‖ * ‖e‖ := norm_smul _ _
        _ = 1 + δ := by
          rw [he, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + δ)]
    have hed : edist x y = ENNReal.ofReal (1 + δ) := by
      rw [edist_dist, hxy]
    have htarget : ENNReal.ofReal (1 + δ) ≤ ENNReal.ofReal 1 + ε := by
      calc
        ENNReal.ofReal (1 + δ) ≤ ENNReal.ofReal (1 + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal 1 + ENNReal.ofReal (ε : ℝ) := by
          rw [ENNReal.ofReal_add (by norm_num) hεR.le]
        _ = ENNReal.ofReal 1 + ε := by simp
    let boundary : Set (EuclideanSpace ℝ (Fin 2)) :=
      frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) \ (∅ : Set (EuclideanSpace ℝ (Fin 2)))
    have houter :
        (⨅ p : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ⨅ q : ↥boundary, edist (p : EuclideanSpace ℝ (Fin 2)) q) ≤
        ⨅ q : ↥boundary, edist x q :=
      iInf_le (fun p : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        ⨅ q : ↥boundary, edist (p : EuclideanSpace ℝ (Fin 2)) q) ⟨x, hx⟩
    let yBoundary : ↥boundary := ⟨y, ⟨hyfront, Set.notMem_empty y⟩⟩
    have hinner : (⨅ q : ↥boundary, edist x q) ≤ edist x yBoundary :=
      iInf_le (fun q : ↥boundary => edist x q) yBoundary
    calc
      (⨅ p : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ⨅ q : ↥boundary, edist (p : EuclideanSpace ℝ (Fin 2)) q) ≤
          ⨅ q : ↥boundary, edist x q := houter
      _ ≤ edist x yBoundary := hinner
      _ = ENNReal.ofReal (1 + δ) := hed
      _ ≤ ENNReal.ofReal 1 + ε := htarget
  · apply le_iInf
    intro x
    apply le_iInf
    intro y
    have hxnorm : dist (x : EuclideanSpace ℝ (Fin 2)) 0 < 1 := x.property
    have hyfront : (y : EuclideanSpace ℝ (Fin 2)) ∈
        frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) := y.property.1
    have hysphere := Metric.frontier_ball_subset_sphere hyfront
    have hynorm : dist (y : EuclideanSpace ℝ (Fin 2)) 0 = 2 := by
      simpa [dist_comm] using hysphere
    have hxzero : dist (0 : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) < 1 := by
      simpa [dist_comm] using hxnorm
    have hynorm0 : dist (0 : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) = 2 := by
      simpa [dist_comm] using hynorm
    have htri := dist_triangle (0 : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
      (y : EuclideanSpace ℝ (Fin 2))
    have hdist : 1 ≤ dist (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) := by
      linarith [hynorm0]
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hdist

end PaperFormalization.Internal

end
