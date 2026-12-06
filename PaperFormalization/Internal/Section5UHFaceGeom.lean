module

public import PaperFormalization.Internal.Section5UHFaceCharts
public import PaperFormalization.Internal.Section5UHFaceChartPath
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Face step of Lemma 5.5: one-sided chart geometry

For chart data `section5_uh_face_chart D L ρ b c R q rh rv` of an open set `D`: points strictly below the
graph are outside `closure D`, graph points are in `closure D`, frontier points near `b` are graph points,
points near `b` outside `closure D` are below the graph, and `q` is `L`-Lipschitz. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal

namespace PaperFormalization.Internal

variable {n : ℕ}

theorem section5_uh_face_decomp
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (c p : EuclideanSpace ℝ (Fin n)) :
    c + R.symm (WithLp.toLp 2 ((R (p - c)).fst, (R (p - c)).snd)) = p := by
  rw [section5C_decomp]; abel

/-- Vertical distance of two chart points over the same base point. -/
theorem section5_uh_face_cpt_dist (c : EuclideanSpace ℝ (Fin n))
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) (τ τ' : ℝ) :
    dist (section5_uh_face_cpt c R q y τ) (section5_uh_face_cpt c R q y τ') = |τ - τ'| := by
  rw [dist_eq_norm, section5_uh_face_cpt, section5_uh_face_cpt, section5F_split R y (q y - τ), section5F_split R y (q y - τ'),
    add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, section5F_norm_vert, mul_one,
    Real.norm_eq_abs, abs_sub_comm]
  congr 1
  ring

/-- `q` is `L`-Lipschitz on the horizontal ball. -/
theorem section5_uh_face_chart_lip {D : Set (EuclideanSpace ℝ (Fin n))} {L ρ : ℝ}
    {b c : EuclideanSpace ℝ (Fin n)}
    {R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {rh rv : ℝ}
    (hch : section5_uh_face_chart D L ρ b c R q rh rv) {y y' : EuclideanSpace ℝ (Fin (n - 1))}
    (hy : y ∈ Metric.ball 0 rh) (hy' : y' ∈ Metric.ball 0 rh) : |q y - q y'| ≤ L * ‖y - y'‖ := by
  have := (convex_ball (0 : EuclideanSpace ℝ (Fin (n - 1))) rh).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hch.2.2.1 z hz).1) (fun z hz => (hch.2.2.1 z hz).2) hy' hy
  simpa [Real.norm_eq_abs] using this

/-- Points strictly below the graph in the cylinder are outside `closure D`. -/
theorem section5_uh_face_below_not_closure {D : Set (EuclideanSpace ℝ (Fin n))} {L ρ : ℝ}
    {b c : EuclideanSpace ℝ (Fin n)}
    {R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {rh rv : ℝ}
    (hch : section5_uh_face_chart D L ρ b c R q rh rv) {p : EuclideanSpace ℝ (Fin n)}
    (h1 : ‖(R (p - c)).fst‖ < rh) (h2 : |(R (p - c)).snd| < rv)
    (h3 : (R (p - c)).snd < q (R (p - c)).fst) : p ∉ closure D := by
  let A : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖(R (x - c)).fst‖ < rh}
  have hA : IsOpen A :=
    isOpen_lt ((section5CFst R).continuous.comp (continuous_id.sub continuous_const)).norm continuous_const
  have hF : ContinuousOn (fun x => (R (x - c)).snd - q (R (x - c)).fst) A := by
    intro x hx
    have hq : ContinuousAt q (R (x - c)).fst :=
      (hch.2.2.1 _ (by rw [mem_ball_zero_iff]; exact hx)).1.continuousAt
    have hfst : Continuous (fun x : EuclideanSpace ℝ (Fin n) => (R (x - c)).fst) :=
      (section5CFst R).continuous.comp (continuous_id.sub continuous_const)
    have hsnd : Continuous (fun x : EuclideanSpace ℝ (Fin n) => (R (x - c)).snd) :=
      (section5CSnd R).continuous.comp (continuous_id.sub continuous_const)
    exact (hsnd.continuousAt.sub (ContinuousAt.comp (g := q)
      (f := fun y : EuclideanSpace ℝ (Fin n) => (R (y - c)).fst) hq hfst.continuousAt)).continuousWithinAt
  let O : Set (EuclideanSpace ℝ (Fin n)) :=
    (A ∩ (fun x => (R (x - c)).snd - q (R (x - c)).fst) ⁻¹' Set.Iio 0) ∩ {x | |(R (x - c)).snd| < rv}
  have hO : IsOpen O := (hF.isOpen_inter_preimage hA isOpen_Iio).inter
    (isOpen_lt (continuous_abs.comp ((section5CSnd R).continuous.comp
      (continuous_id.sub continuous_const))) continuous_const)
  have hOD : Disjoint O D := by
    rw [Set.disjoint_left]
    intro x hx hxD
    have hiff := hch.2.2.2.2.1 _ _ hx.1.1 hx.2
    rw [section5_uh_face_decomp] at hiff
    have := hiff.1 hxD
    have h' : (R (x - c)).snd - q (R (x - c)).fst < 0 := hx.1.2
    linarith
  have hpO : p ∈ O := ⟨⟨h1, by simp only [Set.mem_preimage, Set.mem_Iio]; linarith⟩, h2⟩
  exact fun hp => Set.disjoint_left.1 (hOD.closure_right hO) hpO hp

/-- Points above the graph are in `D`; graph points are in `closure D`. -/
theorem section5_uh_face_graph_mem_closure {D : Set (EuclideanSpace ℝ (Fin n))} {L ρ : ℝ}
    {b c : EuclideanSpace ℝ (Fin n)}
    {R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {rh rv : ℝ}
    (hch : section5_uh_face_chart D L ρ b c R q rh rv) {y : EuclideanSpace ℝ (Fin (n - 1))}
    (hy : ‖y‖ < rh) :
    (∀ s, 0 < s → s < rv / 2 → section5_uh_face_cpt c R q y (-s) ∈ D) ∧
    section5_uh_face_cpt c R q y 0 ∈ closure D := by
  have hq := hch.2.2.2.1 y (by simpa using hy)
  have hin : ∀ s, 0 < s → s < rv / 2 → section5_uh_face_cpt c R q y (-s) ∈ D := by
    intro s hs hs'
    refine (hch.2.2.2.2.1 y _ hy ?_).2 (by linarith)
    rw [abs_lt] at hq ⊢
    constructor <;> linarith
  refine ⟨hin, Metric.mem_closure_iff.2 fun ζ hζ => ?_⟩
  have hrv := hch.2.1
  have hpos : 0 < min (ζ / 2) (rv / 4) := lt_min (half_pos hζ) (by linarith)
  refine ⟨_, hin (min (ζ / 2) (rv / 4)) hpos ((min_le_right _ _).trans_lt (by linarith)), ?_⟩
  rw [section5_uh_face_cpt_dist, zero_sub, abs_neg, abs_neg, abs_of_pos hpos]
  exact (min_le_left _ _).trans_lt (half_lt_self hζ)

/-- Near `b`, a point outside `closure D` is strictly below the graph, and a frontier point is on it. -/
theorem section5_uh_face_chart_side {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D) {L ρ : ℝ}
    {b c : EuclideanSpace ℝ (Fin n)}
    {R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {rh rv : ℝ}
    (hch : section5_uh_face_chart D L ρ b c R q rh rv) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ Metric.ball b ρ) :
    (p ∉ closure D → (R (p - c)).snd < q (R (p - c)).fst) ∧
    (p ∈ frontier D → (R (p - c)).snd = q (R (p - c)).fst) := by
  have hc := hch.2.2.2.2.2 p hp
  have hrh := hch.1
  have hrv := hch.2.1
  have h1 : ‖(R (p - c)).fst‖ < rh := by linarith [hc.1]
  have h2 : |(R (p - c)).snd| < rv := by linarith [hc.2]
  have hiff := hch.2.2.2.2.1 _ _ h1 h2
  rw [section5_uh_face_decomp] at hiff
  have hgraph : (R (p - c)).snd = q (R (p - c)).fst → p ∈ closure D := by
    intro he
    have hm := (section5_uh_face_graph_mem_closure hch h1).2
    have hpe : section5_uh_face_cpt c R q (R (p - c)).fst 0 = p := by
      rw [section5_uh_face_cpt, sub_zero, ← he, section5_uh_face_decomp]
    rwa [hpe] at hm
  refine ⟨fun hpD => ?_, fun hpF => ?_⟩
  · rcases lt_trichotomy (R (p - c)).snd (q (R (p - c)).fst) with hlt | heq | hgt
    · exact hlt
    · exact absurd (hgraph heq) hpD
    · exact absurd (subset_closure (hiff.2 hgt)) hpD
  · have hpD : p ∉ D := fun h => hpF.2 (by rwa [hD.interior_eq])
    rcases lt_trichotomy (R (p - c)).snd (q (R (p - c)).fst) with hlt | heq | hgt
    · exact absurd hpF.1 (section5_uh_face_below_not_closure hch h1 h2 hlt)
    · exact heq
    · exact absurd (hiff.2 hgt) hpD

end PaperFormalization.Internal
