module

public import PaperFormalization.Internal.Section5QGStatement
public import PaperFormalization.Internal.Section5QGLemmas
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.Connected

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- QG: the corrected thick-gap patch statement holds. -/
theorem section5_thick_gap_patch : thick_gap_patch_statement := by
  intro n R₀ η ε hR hη hη1 hηε Q h a Ω D hDΩ hρ hsep hne hcont hface U hgap x hx
  obtain ⟨ρ, hρ1, hρd⟩ := hρ
  have hDiDD : ∀ i : Fin 2, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1 := by
    intro i; fin_cases i
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  obtain ⟨hxU, hxR, hxh1, hxh0, hxy⟩ := hx
  have hxcl : x ∉ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := fun hc => hxU.2 hc
  rcases lt_or_ge (Metric.infDist x ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) (η / 8)
    with hlt | hge
  · left
    refine ⟨hlt, ?_⟩
    obtain ⟨y, hy, hxy'⟩ := (Metric.infDist_lt_iff hne).1 hlt
    obtain ⟨i, hyi⟩ : ∃ i : Fin 2, y ∈ (D i : Set (EuclideanSpace ℝ (Fin n))) := by
      rcases hy with hy | hy
      · exact ⟨0, hy⟩
      · exact ⟨1, hy⟩
    have hxi : x ∉ (D i : Set (EuclideanSpace ℝ (Fin n))) :=
      fun hh => hxcl (subset_closure (hDiDD i hh))
    obtain ⟨x₀, hseg, hfr⟩ := section5_qg_segment_frontier _ (D i).isOpen hxi hyi
    have hdist : dist x x₀ ≤ dist x y := by
      have := (convex_closedBall x (dist x y)).segment_subset
        (Metric.mem_closedBall_self dist_nonneg) (by rw [Metric.mem_closedBall, dist_comm]) hseg
      have h5 := Metric.mem_closedBall.1 this
      rwa [dist_comm] at h5
    have hx₀cl : x₀ ∈ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) :=
      closure_mono (hDiDD i) (frontier_subset_closure hfr)
    have hρfr : ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x₀ y := fun y hy =>
      section5_qg_closure_dist _ _ ρ hρd x₀ hx₀cl y (subset_closure hy)
    have hx₀Ω : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
      by_contra hno
      have hcl : x₀ ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        closure_mono (Set.union_subset (hDΩ 0) (hDΩ 1)) hx₀cl
      have hf : x₀ ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [frontier, Ω.isOpen.interior_eq]; exact ⟨hcl, hno⟩
      have := hρfr x₀ hf
      simp at this
      linarith
    have hball : Metric.ball x₀ (η / 2) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      section5_qg_ball_subset _ Ω.isOpen hx₀Ω (by linarith) (fun y hy => by
        have := hρfr y hy; linarith)
    refine ⟨i, x₀, hfr, lt_of_le_of_lt hdist hxy', hball, ?_⟩
    intro l hl
    have hcd : ∀ p ∈ closure (D i : Set (EuclideanSpace ℝ (Fin n))),
        ∀ q ∈ closure (D l : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist p q := by
      have h01 := section5_qg_closure_dist (D 0 : Set (EuclideanSpace ℝ (Fin n))) (D 1) ε hsep
      fin_cases i <;> fin_cases l
      · exact absurd rfl hl
      · exact h01
      · intro p hp q hq; rw [dist_comm]; exact h01 q hq p hp
      · exact absurd rfl hl
    refine Set.disjoint_left.2 fun z hz hzc => ?_
    have := hcd x₀ (frontier_subset_closure hfr) z hzc
    rw [Metric.mem_ball, dist_comm] at hz
    linarith
  · right
    refine ⟨hge, ?_⟩
    intro z hz
    have hr1 : min (η / 16) (R₀ / 2) ≤ η / 16 := min_le_left _ _
    have hr2 : min (η / 16) (R₀ / 2) ≤ R₀ / 2 := min_le_right _ _
    have hr0 : 0 < min (η / 16) (R₀ / 2) := lt_min (by linarith) (by linarith)
    have hnorm : ∀ w ∈ Metric.ball x (min (η / 16) (R₀ / 2)), ‖(Q (w - a)).fst‖ < R₀ := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have h1 : ‖(Q (w - a)).fst - (Q (x - a)).fst‖ < R₀ / 2 := by
        have : (Q (w - a)).fst - (Q (x - a)).fst = (Q (w - x)).fst := by
          have h6 : Q (w - x) = Q (w - a) - Q (x - a) := by rw [← map_sub]; congr 1; abel
          rw [h6]; rfl
        rw [this]
        calc ‖(Q (w - x)).fst‖ ≤ ‖Q (w - x)‖ := WithLp.norm_fst_le _ _
          _ = ‖w - x‖ := Q.norm_map _
          _ < R₀ / 2 := by linarith
      have h2 : ‖(Q (x - a)).fst - 0‖ < R₀ / 4 := hxy
      calc ‖(Q (w - a)).fst‖ ≤ ‖(Q (w - a)).fst - (Q (x - a)).fst‖ + ‖(Q (x - a)).fst - 0‖ := by
            simpa using norm_add_le ((Q (w - a)).fst - (Q (x - a)).fst) ((Q (x - a)).fst - 0)
        _ < R₀ := by linarith
    have hbad : ∀ v ∈ Metric.ball x (min (η / 16) (R₀ / 2)),
        v ∉ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
      intro v hv hvc
      have h0 := (Metric.mem_closure_iff_infDist_zero hne).1 hvc
      have h3 := Metric.infDist_le_infDist_add_dist
        (x := x) (y := v) (s := (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
      rw [Metric.mem_ball] at hv
      have h7 := dist_comm x v
      linarith
    have hmeet : ∀ (F : EuclideanSpace ℝ (Fin n) → ℝ),
        ContinuousOn F (Metric.ball x (min (η / 16) (R₀ / 2))) → 0 < F x →
        (∀ v ∈ Metric.ball x (min (η / 16) (R₀ / 2)), F v = 0 → False) →
        ∀ w ∈ Metric.ball x (min (η / 16) (R₀ / 2)), 0 < F w := by
      intro F hF hFx hno w hw
      by_contra hneg
      push Not at hneg
      obtain ⟨v, hv, hv0⟩ := Metric.isPreconnected_ball.intermediate_value hw
        (Metric.mem_ball_self hr0) hF ⟨hneg, hFx.le⟩
      exact hno v hv hv0
    have hcts : ∀ i, ContinuousOn (fun w => (h i) (Q (w - a)).fst)
        (Metric.ball x (min (η / 16) (R₀ / 2))) := by
      intro i
      refine (hcont i).comp (by fun_prop) (fun w hw => ?_)
      rw [mem_ball_zero_iff]; exact hnorm w hw
    have hF0 := hmeet (fun w => ε / 2 + h 0 (Q (w - a)).fst - (Q (w - a)).snd)
      (((hcts 0).const_add _).sub (by fun_prop)) (by linarith)
      (fun v hv h0 => hbad v hv (closure_mono (hDiDD 0) (hface 0 ⟨hnorm v hv, by rw [if_pos rfl]; linarith⟩)))
    have hF1 := hmeet (fun w => (Q (w - a)).snd + ε / 2 - h 1 (Q (w - a)).fst)
      ((by fun_prop : ContinuousOn (fun w => (Q (w - a)).snd + ε / 2) _).sub (hcts 1))
      (by linarith)
      (fun v hv h0 => hbad v hv (closure_mono (hDiDD 1) (hface 1 ⟨hnorm v hv, by rw [if_neg (by decide)]; linarith⟩)))
    have hzb := hnorm z hz
    have := hF0 z hz
    have := hF1 z hz
    apply hgap
    refine ⟨trivial, hzb, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · rw [sub_zero]; exact hzb

end PaperFormalization.Internal
