module

public import PaperFormalization.Internal.Section5UHFaceGeom
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Face step of Lemma 5.5: shallow chart points lie in the exterior collar

For an inclusion `D ⊆ Ω` with clearance `ρc > 1` from `∂Ω` and gap `ε` to the other inclusion `D'`, the
chart point at depth `τ < min(ε, δ, 1, rv/4)` below `∂D` lies in `Ω`, outside `closure D` and `closure D'`,
and within `δ` of `D`. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal

namespace PaperFormalization.Internal

variable {n : ℕ}

theorem section5_uh_face_depth_mem {D D' Ω : Set (EuclideanSpace ℝ (Fin n))} {L ρ : ℝ}
    {b c : EuclideanSpace ℝ (Fin n)}
    {R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {rh rv : ℝ}
    (hch : section5_uh_face_chart D L ρ b c R q rh rv)
    (hΩ : IsOpen Ω) (hDΩ : D ⊆ Ω) {ρc : ℝ} (hρc : 1 < ρc)
    (hcl : ∀ x ∈ D, ∀ y ∈ frontier Ω, ρc ≤ dist x y)
    {ε : ℝ} (hgap : ∀ x ∈ D, ∀ y ∈ D', ε ≤ dist x y) {δ : ℝ}
    {y : EuclideanSpace ℝ (Fin (n - 1))} (hy : ‖y‖ < rh) {τ : ℝ} (hτ0 : 0 < τ) (hτε : τ < ε)
    (hτδ : τ < δ) (hτ1 : τ < 1) (hτr : τ < rv / 4) :
    section5_uh_face_cpt c R q y τ ∈ Ω ∧ section5_uh_face_cpt c R q y τ ∉ closure D ∧
      section5_uh_face_cpt c R q y τ ∉ closure D' ∧
      ∃ d ∈ D, dist (section5_uh_face_cpt c R q y τ) d < δ := by
  have hgr := section5_uh_face_graph_mem_closure hch hy
  have hq := hch.2.2.2.1 y (by simpa using hy)
  have hrv := hch.2.1
  have hPg : dist (section5_uh_face_cpt c R q y τ) (section5_uh_face_cpt c R q y 0) = τ := by
    rw [section5_uh_face_cpt_dist, sub_zero, abs_of_pos hτ0]
  have hRP : R (section5_uh_face_cpt c R q y τ - c) = WithLp.toLp 2 (y, q y - τ) := by
    simp [section5_uh_face_cpt]
  -- outside `closure D`
  have hnD : section5_uh_face_cpt c R q y τ ∉ closure D := by
    refine section5_uh_face_below_not_closure hch ?_ ?_ ?_ <;> rw [hRP]
    · simpa using hy
    · rw [abs_lt] at hq ⊢
      simp only [WithLp.toLp_snd]
      constructor <;> linarith
    · simp only [WithLp.toLp_snd, WithLp.toLp_fst]
      linarith
  -- outside `closure D'`
  have hF1 : closure D ⊆ {p | ∀ z ∈ D', ε ≤ dist p z} := by
    refine closure_minimal (fun x hx z hz => hgap x hx z hz) ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hF2 : closure D' ⊆ {p | ε ≤ dist (section5_uh_face_cpt c R q y 0) p} :=
    closure_minimal (fun z hz => hF1 hgr.2 z hz)
      (isClosed_le continuous_const (continuous_const.dist continuous_id))
  have hnD' : section5_uh_face_cpt c R q y τ ∉ closure D' := by
    intro hP
    have h := hF2 hP
    simp only [Set.mem_ofPred_eq] at h
    rw [dist_comm, hPg] at h
    linarith
  -- a nearby point of `D`
  set s : ℝ := min (min ((δ - τ) / 2) ((1 - τ) / 2)) (rv / 4) with hs
  have hs0 : 0 < s := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hsδ : s ≤ (δ - τ) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hs1 : s ≤ (1 - τ) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hsr : s ≤ rv / 4 := min_le_right _ _
  have hd : section5_uh_face_cpt c R q y (-s) ∈ D := hgr.1 s hs0 (by linarith)
  have hPd : dist (section5_uh_face_cpt c R q y τ) (section5_uh_face_cpt c R q y (-s)) = τ + s := by
    rw [section5_uh_face_cpt_dist, sub_neg_eq_add, abs_of_pos (show (0 : ℝ) < τ + s by linarith)]
  -- inside `Ω`
  have hsub : Metric.ball (section5_uh_face_cpt c R q y (-s)) ρc ⊆ Ω ∪ (closure Ω)ᶜ := by
    intro p hp
    by_contra h
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at h
    have hfr : p ∈ frontier Ω := ⟨h.2, by rw [hΩ.interior_eq]; exact h.1⟩
    have := hcl _ hd p hfr
    rw [Metric.mem_ball, dist_comm] at hp
    linarith
  have hball := Metric.isPreconnected_ball.subset_left_of_subset_union hΩ isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hsub
    ⟨_, Metric.mem_ball_self (by linarith), hDΩ hd⟩
  refine ⟨hball ?_, hnD, hnD', _, hd, by rw [hPd]; linarith⟩
  rw [Metric.mem_ball, hPd]
  linarith

end PaperFormalization.Internal
