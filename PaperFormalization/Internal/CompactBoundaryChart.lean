module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.MetricSpace.Lipschitz
import PaperFormalization.Internal.GraphParametrization
import PaperFormalization.Internal.OrthonormalEpigraph

/-!
# Compact boundary graph patches

A normalized local Lipschitz graph admits a smaller closed parameter ball whose
physical graph is compact and lies in the frontier. The same patch contains
every frontier point in a sufficiently small ambient ball about the chart center.
-/

set_option autoImplicit false

public section

open scoped NNReal

namespace PaperFormalization.Internal

/-- A normalized local Lipschitz epigraph has a compact boundary graph patch that
contains the frontier in an ambient ball, with one radius controlling all clauses. -/
theorem exists_compact_boundary_graph_patch
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (Q : E ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    {r : ℝ} (hr : 0 < r) {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ0 : φ 0 = 0) (hφ : LipschitzOnWith K φ (Metric.ball 0 r)) {Ω : Set E}
    (hΩ : ∀ (y : EuclideanSpace ℝ (Fin d)) (t : ℝ), ‖y‖ < r → |t| < r →
      (x + Q.symm (WithLp.toLp 2 (y, t)) ∈ Ω ↔ φ y < t)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧
      (∀ y ∈ Metric.closedBall 0 ρ, |φ y| < r) ∧
      IsCompact ((fun y ↦ x + Q.symm (WithLp.toLp 2 (y, φ y))) ''
        Metric.closedBall 0 ρ) ∧
      ((fun y ↦ x + Q.symm (WithLp.toLp 2 (y, φ y))) '' Metric.closedBall 0 ρ ⊆
        frontier Ω) ∧
      frontier Ω ∩ Metric.ball x ρ ⊆
        (fun y ↦ x + Q.symm (WithLp.toLp 2 (y, φ y))) '' Metric.closedBall 0 ρ := by
  have hK : 0 < (K : ℝ) + 1 := add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one
  obtain ⟨ρ, hρ, hρsmall⟩ := exists_between (lt_min hr (div_pos hr hK))
  have hρr : ρ < r := (lt_min_iff.mp hρsmall).1
  have hKρ : (K : ℝ) * ρ < r := by
    calc
      (K : ℝ) * ρ ≤ ((K : ℝ) + 1) * ρ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hρ.le
      _ = ρ * ((K : ℝ) + 1) := mul_comm _ _
      _ < r := (lt_div_iff₀ hK).mp (lt_min_iff.mp hρsmall).2
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ⊆
      Metric.ball 0 r := by
    intro y hy
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hρr)
  have hheight (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ Metric.closedBall 0 ρ) :
      |φ y| < r := by
    have hbound : |φ y| ≤ (K : ℝ) * ‖y‖ := by
      simpa only [hφ0, dist_zero_right, Real.norm_eq_abs] using
        hφ.dist_le_mul y (hsub hy) 0 (Metric.mem_ball_self hr)
    exact (hbound.trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) K.coe_nonneg)).trans_lt hKρ
  refine ⟨ρ, hρ, hρr, hheight, ?_, ?_, ?_⟩
  · exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ).image_of_continuousOn
      (lipschitzOnWith_graph_parametrization x Q (hφ.mono hsub)).continuousOn
  · rintro z ⟨y, hy, rfl⟩
    exact (mem_frontier_iff_eq_of_orthonormal_local_strict_epigraph x Q hφ.continuousOn hΩ
      (mem_ball_zero_iff.mp (hsub hy)) (hheight y hy)).mpr rfl
  · intro z hz
    let w : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) := Q (z - x)
    have hw : ‖w‖ < ρ := by
      change ‖Q (z - x)‖ < ρ
      rw [Q.norm_map]
      simpa only [Metric.mem_ball, dist_eq_norm] using hz.2
    have hy : ‖w.fst‖ < ρ := (WithLp.norm_fst_le _ w).trans_lt hw
    have ht : |w.snd| < ρ := by
      simpa only [Real.norm_eq_abs] using (WithLp.norm_snd_le _ w).trans_lt hw
    have hcoordinates : x + Q.symm (WithLp.toLp 2 (w.fst, w.snd)) = z := by
      have hwPair : WithLp.toLp 2 (w.fst, w.snd) = w := rfl
      rw [hwPair]
      change x + Q.symm (Q (z - x)) = z
      rw [Q.symm_apply_apply, add_comm, sub_add_cancel]
    have hgraph : φ w.fst = w.snd :=
      (mem_frontier_iff_eq_of_orthonormal_local_strict_epigraph x Q hφ.continuousOn hΩ
        (hy.trans hρr) (ht.trans hρr)).mp (by rw [hcoordinates]; exact hz.1)
    refine ⟨w.fst, mem_closedBall_zero_iff.mpr hy.le, ?_⟩
    change x + Q.symm (WithLp.toLp 2 (w.fst, φ w.fst)) = z
    rw [hgraph]
    exact hcoordinates

end PaperFormalization.Internal

end
