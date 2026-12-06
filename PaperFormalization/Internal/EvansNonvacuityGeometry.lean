module

public import PaperFormalization.Frozen.EvansC1Boundary
public import PaperFormalization.Internal.DongLiNonvacuityCoordinates
public import PaperFormalization.Internal.DongLiNonvacuityScalar
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The literal ball/global-graph C¹ boundary witness for the unit disk. -/

set_option autoImplicit false

@[expose] public section

open scoped ContDiff Topology
open Filter

namespace PaperFormalization.Internal

noncomputable def evans_unit_disk_bump :
    ContDiffBump (0 : dongli_E 1) :=
  { rIn := 1 / 4
    rOut := 1 / 2
    rIn_pos := by norm_num
    rIn_lt_rOut := by norm_num }

noncomputable def evans_unit_disk_graph (y : dongli_E 1) : ℝ :=
  - (evans_unit_disk_bump y * Real.sqrt (1 - ‖y‖ ^ 2))

theorem evans_unit_disk_graph_spec :
    ContDiff ℝ 1 evans_unit_disk_graph ∧
      ∀ y : dongli_E 1, ‖y‖ ≤ 1 / 4 →
        evans_unit_disk_graph y = -Real.sqrt (1 - ‖y‖ ^ 2) := by
  have hb : ContDiff ℝ 1 (fun y : dongli_E 1 => evans_unit_disk_bump y) :=
    (evans_unit_disk_bump.contDiff (n := ⊤)).of_le (by norm_num)
  have hgraph : ContDiff ℝ 1 evans_unit_disk_graph := by
    apply contDiff_iff_contDiffAt.2
    intro y
    by_cases hy : ‖y‖ < 3 / 4
    · have hpos : 0 < 1 - ‖y‖ ^ 2 := by
        have hn : 0 ≤ ‖y‖ := norm_nonneg y
        nlinarith
      have hsqrt : ContDiffAt ℝ 1
          (fun z : dongli_E 1 => Real.sqrt (1 - ‖z‖ ^ 2)) y := by
        apply (Real.contDiffAt_sqrt (x := 1 - ‖y‖ ^ 2) hpos.ne').comp y
        exact contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt
      change ContDiffAt ℝ 1
        (fun z : dongli_E 1 =>
          -(evans_unit_disk_bump z * Real.sqrt (1 - ‖z‖ ^ 2))) y
      exact (hb.contDiffAt.mul hsqrt).neg
    · have hnot : y ∉ tsupport (evans_unit_disk_bump : dongli_E 1 → ℝ) := by
        intro hmem
        have hc := evans_unit_disk_bump.tsupport_eq.subset hmem
        have hn : ‖y‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, evans_unit_disk_bump] using hc
        have hy' : 3 / 4 ≤ ‖y‖ := le_of_not_gt hy
        linarith
      have hzero : (evans_unit_disk_bump : dongli_E 1 → ℝ) =ᶠ[𝓝 y] 0 :=
        (notMem_tsupport_iff_eventuallyEq).mp hnot
      have hγzero : evans_unit_disk_graph =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [hzero] with z hz
        simp [evans_unit_disk_graph, hz]
      exact (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : dongli_E 1 => (0 : ℝ)) y).congr_of_eventuallyEq hγzero
  refine ⟨hgraph, ?_⟩
  intro y hy
  have hbval : evans_unit_disk_bump y = 1 := by
    apply evans_unit_disk_bump.one_of_mem_closedBall
    simpa [Metric.mem_closedBall, evans_unit_disk_bump] using hy
  simp [evans_unit_disk_graph, hbval]

theorem evans_unit_disk_point_iff
    (x z : dongli_E 2)
    (Q : dongli_E 2 ≃ₗᵢ[ℝ] dongli_Y 2)
    (hQ : Q x = WithLp.toLp 2 (0, (-1 : ℝ)))
    (hz : z ∈ Metric.ball x (1 / 8)) :
    z ∈ Metric.ball (0 : dongli_E 2) 1 ↔
      evans_unit_disk_graph (Q z).ofLp.1 < (Q z).ofLp.2 := by
  have hzdist : dist z x < 1 / 8 := Metric.mem_ball.mp hz
  have hcoord : ‖Q (z - x)‖ < 1 / 8 := by
    rw [Q.norm_map]
    simpa [dist_eq_norm] using hzdist
  have ha : ‖(Q (z - x)).ofLp.1‖ ≤ 1 / 8 :=
    (WithLp.norm_fst_le (dongli_E 1) (Q (z - x))).trans (le_of_lt hcoord)
  have hcoord_lt_one : ‖Q (z - x)‖ < 1 := hcoord.trans (by norm_num)
  have hs : (Q (z - x)).ofLp.2 < 1 := by
    have hsn := WithLp.norm_snd_le (dongli_E 1) (Q (z - x))
    rw [Real.norm_eq_abs] at hsn
    exact (le_abs_self _).trans_lt (hsn.trans_lt hcoord_lt_one)
  have hq : Q (z - x) = Q z - WithLp.toLp 2 (0, (-1 : ℝ)) := by
    rw [map_sub, hQ]
  have hfirst : (Q (z - x)).ofLp.1 = (Q z).ofLp.1 := by
    rw [hq]
    simp
  have hsecond : (Q (z - x)).ofLp.2 = (Q z).ofLp.2 + 1 := by
    rw [hq]
    simp
  have hnormsq := dongli_disk_norm_sq x z Q hQ
  have hball : z ∈ Metric.ball (0 : dongli_E 2) 1 ↔
      ‖(Q (z - x)).ofLp.1‖ ^ 2 + ((Q (z - x)).ofLp.2 - 1) ^ 2 < 1 := by
    change dist z 0 < 1 ↔ _
    rw [dist_zero_right, ← hnormsq]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  have hlocal := evans_unit_disk_graph_spec.2 (Q (z - x)).ofLp.1
    (ha.trans (by norm_num))
  have htarget :
      evans_unit_disk_graph (Q z).ofLp.1 < (Q z).ofLp.2 ↔
        1 - Real.sqrt (1 - ‖(Q (z - x)).ofLp.1‖ ^ 2) < (Q (z - x)).ofLp.2 := by
    rw [← hfirst, hlocal, hsecond]
    constructor <;> intro h <;> linarith
  exact hball.trans
    ((dongli_disk_graph_iff ‖(Q (z - x)).ofLp.1‖ (Q (z - x)).ofLp.2 hs).trans
      htarget.symm)

theorem evans_unit_disk_c1_boundary :
    PaperFormalization.Geometry.evans_c1_boundary
      ⟨Metric.ball (0 : dongli_E 2) 1, Metric.isOpen_ball⟩ := by
  intro x hx
  have hnorm : ‖x‖ = 1 := by
    simpa using Metric.frontier_ball_subset_sphere hx
  obtain ⟨Q, hQ⟩ := dongli_disk_inward_coordinates x hnorm
  have hgraph := evans_unit_disk_graph_spec.1
  refine ⟨1 / 8, by norm_num, Q, evans_unit_disk_graph, hgraph, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hzW, hzball⟩
    exact ⟨hzball, (evans_unit_disk_point_iff x z Q hQ hzball).mp hzW⟩
  · rintro ⟨hzball, hzgraph⟩
    exact ⟨(evans_unit_disk_point_iff x z Q hQ hzball).mpr hzgraph, hzball⟩

end PaperFormalization.Internal

end
