module

public import PaperFormalization.Internal.DongLiC1BetaLocal
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.EvansC1Boundary
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false

public section
open scoped NNReal ENNReal ContDiff Topology
open Filter
namespace PaperFormalization.Internal
local notation "E" => (fun n : ℕ => EuclideanSpace ℝ (Fin n))
local notation "O" => (fun n : ℕ => TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))

/-- A local C¹ graph can be replaced by a global C¹ graph on a smaller ball. -/
theorem section2_local_c1_graph_cutoff {m : ℕ} {r : ℝ} (hr : 0 < r)
    {f : E m → ℝ} (hf : ContDiffOn ℝ 1 f (Metric.ball 0 r)) :
    ∃ g : E m → ℝ, ContDiff ℝ 1 g ∧ Set.EqOn g f (Metric.ball 0 (r / 4)) := by
  let b : ContDiffBump (0 : E m) :=
    ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun y => b y * f y, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Metric.ball (0 : E m) r
    · exact b.contDiff.contDiffAt.mul (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hy))
    · have hy' : y ∉ Metric.closedBall (0 : E m) (r / 2) := by
        simp only [Metric.mem_ball, dist_zero_right, not_lt] at hy
        simp only [Metric.mem_closedBall, dist_zero_right, not_le]
        linarith
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy')] with z hz
      have hb : b z = 0 := b.zero_of_le_dist (by
        change r / 2 ≤ dist z 0
        exact le_of_lt (by simpa using hz))
      simp only [hb, zero_mul]
  · intro y hy
    change b y * f y = f y
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]

/-- The frozen local C¹,β predicate implies both boundary predicates. -/
theorem section2_c1beta_boundary_bridges : ∀
    (n : ℕ), 2 ≤ n → ∀ (β : ℝ≥0) (W : O n),
    Section2.section2_has_c1beta_boundary β W →
    Geometry.has_lipschitz_boundary W ∧ Geometry.evans_c1_boundary W := by
  intro n _ β W hW
  constructor
  · intro x hx
    exact (hW x hx).elim fun r hr => hr.2.elim fun Q hQ => hQ.elim fun f hf => by
      obtain ⟨L, hL⟩ := dongli_c1beta_local_lipschitz β hr.1 hf.2.1 hf.2.2.1
      exact ⟨r, hr.1, Q, f, hf.1, L, hL, hf.2.2.2⟩
  · intro x hx
    exact (hW x hx).elim fun r hr => hr.2.elim fun Q hQ => hQ.elim fun f hf => by
      obtain ⟨g, hg, heq⟩ := section2_local_c1_graph_cutoff hr.1 hf.2.1
      let a := (Q x).ofLp
      let γ : E (n - 1) → ℝ := fun y => g (y - a.1) + a.2
      have hγ : ContDiff ℝ 1 γ := (hg.comp (contDiff_id.sub contDiff_const)).add contDiff_const
      refine ⟨r / 4, div_pos hr.1 (by norm_num), Q, γ, hγ, ?_⟩
      ext z
      have hc : z ∈ Metric.ball x (r / 4) →
          (z ∈ (W : Set (E n)) ↔ γ (Q z).ofLp.1 < (Q z).ofLp.2) := by
        intro hz
        have hn : ‖Q (z - x)‖ < r / 4 := by
          rw [Q.norm_map]
          simpa only [Metric.mem_ball, dist_eq_norm] using hz
        have hy : ‖(Q (z - x)).ofLp.1‖ < r / 4 :=
          (WithLp.norm_fst_le (E (n - 1)) _).trans_lt hn
        have ht : |(Q (z - x)).ofLp.2| < r := by
          have hh := (WithLp.norm_snd_le (E (n - 1)) (Q (z - x))).trans_lt hn
          change |(Q (z - x)).ofLp.2| < r / 4 at hh
          linarith
        have hrecon : x + Q.symm (WithLp.toLp 2 ((Q (z - x)).ofLp.1,
            (Q (z - x)).ofLp.2)) = z := by
          simp only [Prod.mk.eta, WithLp.toLp_ofLp, Q.symm_apply_apply]
          abel
        have hlocal := hf.2.2.2 (Q (z - x)).ofLp.1 (Q (z - x)).ofLp.2
          (by linarith) ht
        rw [hrecon, ← heq (by simpa using hy)] at hlocal
        have hcoord : Q (z - x) = Q z - Q x := map_sub Q z x
        simpa only [γ, a, hcoord, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd,
          lt_sub_iff_add_lt, add_comm] using hlocal
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨h.2, (hc h.2).mp h.1⟩,
        fun h => ⟨(hc h.1).mpr h.2, h.1⟩⟩
end PaperFormalization.Internal
