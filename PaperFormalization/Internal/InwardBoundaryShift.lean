module

public import PaperFormalization.Frozen.LipschitzBoundary
import PaperFormalization.Internal.OrthonormalEpigraph
import Mathlib.Tactic.Linarith

/-!
# Uniform inward shifts near Lipschitz boundary points

The positive vertical direction of an orthonormal boundary chart has unit norm.
Points of the domain closure sufficiently near the chart center lie on or above
the graph, so every sufficiently small positive shift in that direction belongs
to the open domain.
-/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- Near each point of a Lipschitz boundary, one unit direction and one uniform
positive shift range move every nearby closure point into the open domain. -/
theorem exists_unit_inward_shift_mem_of_mem_closure
    {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hboundary : PaperFormalization.Geometry.has_lipschitz_boundary Ω)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ η : ℝ, 0 < η ∧
        ∀ z ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x ρ,
          ∀ t ∈ Set.Ioo (0 : ℝ) η,
            z + t • v ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨r, hr, Q, φ, _, _, hφ, hchart⟩ := hboundary x hx
  let v : EuclideanSpace ℝ (Fin n) :=
    Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [Q.symm.norm_map, WithLp.norm_toLp_snd, norm_one]
  have hquarter : 0 < r / 4 := div_pos hr (by norm_num)
  have hquarter_lt : r / 4 < r := by linarith only [hr]
  have hhalf_lt : r / 4 + r / 4 < r := by linarith only [hr]
  refine ⟨v, hv, r / 4, hquarter, r / 4, hquarter, ?_⟩
  intro z hz t ht
  let w : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) := Q (z - x)
  have hw : ‖w‖ < r / 4 := by
    change ‖Q (z - x)‖ < r / 4
    rw [Q.norm_map]
    simpa only [Metric.mem_ball, dist_eq_norm] using hz.2
  have hy : ‖w.fst‖ < r / 4 := (WithLp.norm_fst_le _ w).trans_lt hw
  have hb : |w.snd| < r / 4 := by
    simpa only [Real.norm_eq_abs] using (WithLp.norm_snd_le _ w).trans_lt hw
  have hcoordinates : x + Q.symm (WithLp.toLp 2 (w.fst, w.snd)) = z := by
    have hwPair : WithLp.toLp 2 (w.fst, w.snd) = w := rfl
    rw [hwPair]
    change x + Q.symm (Q (z - x)) = z
    rw [Q.symm_apply_apply, add_comm, sub_add_cancel]
  have habove : φ w.fst ≤ w.snd := by
    have hzclosure := hz.1
    rw [closure_eq_self_union_frontier] at hzclosure
    rcases hzclosure with hzinside | hzfrontier
    · exact ((hchart w.fst w.snd (hy.trans hquarter_lt) (hb.trans hquarter_lt)).mp
        (by rw [hcoordinates]; exact hzinside)).le
    · exact ((mem_frontier_iff_eq_of_orthonormal_local_strict_epigraph x Q
        hφ.continuousOn hchart (hy.trans hquarter_lt) (hb.trans hquarter_lt)).mp
        (by rw [hcoordinates]; exact hzfrontier)).le
  have hheight : |w.snd + t| < r := by
    calc
      |w.snd + t| ≤ |w.snd| + |t| := abs_add_le _ _
      _ = |w.snd| + t := by rw [abs_of_pos ht.1]
      _ < r / 4 + r / 4 := add_lt_add hb ht.2
      _ < r := hhalf_lt
  have hshift_pair : WithLp.toLp 2 (w.fst, w.snd + t) =
      w + t • WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)) := by
    apply WithLp.ofLp_injective 2
    change (w.fst, w.snd + t) =
      (w.fst, w.snd) + t • ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))
    apply Prod.ext
    · change w.fst = w.fst + t • (0 : EuclideanSpace ℝ (Fin (n - 1)))
      rw [smul_zero, add_zero]
    · change w.snd + t = w.snd + t * (1 : ℝ)
      rw [mul_one]
  have hshift_coordinates : x + Q.symm (WithLp.toLp 2 (w.fst, w.snd + t)) =
      z + t • v := by
    rw [hshift_pair, map_add, map_smul, ← add_assoc]
    change (x + Q.symm (WithLp.toLp 2 (w.fst, w.snd))) + t • v = z + t • v
    rw [hcoordinates]
  have hinside := (hchart w.fst (w.snd + t) (hy.trans hquarter_lt) hheight).mpr
    (habove.trans_lt (lt_add_of_pos_right _ ht.1))
  rwa [hshift_coordinates] at hinside

end PaperFormalization.Internal

end
