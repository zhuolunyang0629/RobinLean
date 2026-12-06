module

public import PaperFormalization.Internal.Section5UHFaceCharts
import Mathlib.Tactic.Linarith

/-! # Face step of Lemma 5.5: uniform charts of translates -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal

namespace PaperFormalization.Internal

variable {n : ℕ}

theorem section5_uh_face_chart_translate {B : Set (EuclideanSpace ℝ (Fin n))} {L ρ : ℝ}
    {b c : EuclideanSpace ℝ (Fin n)}
    {R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {rh rv : ℝ} (t : EuclideanSpace ℝ (Fin n))
    (h : section5_uh_face_chart B L ρ b c R q rh rv) :
    section5_uh_face_chart ((fun x => x + t) '' B) L ρ (b + t) (c + t) R q rh rv := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun y z hy hz => ?_, fun p hp => ?_⟩
  · rw [Set.image_add_right]
    simp only [Set.mem_preimage]
    rw [show c + t + R.symm (WithLp.toLp 2 (y, z)) + -t = c + R.symm (WithLp.toLp 2 (y, z)) by abel]
    exact h.2.2.2.2.1 y z hy hz
  · have hp' : p - t ∈ Metric.ball b ρ := by
      rw [Metric.mem_ball, dist_eq_norm, show p - t - b = p - (b + t) by abel, ← dist_eq_norm]
      exact hp
    rw [show p - (c + t) = p - t - c by abel]
    exact h.2.2.2.2.2 _ hp'

theorem section5_uh_face_chart_mono {B : Set (EuclideanSpace ℝ (Fin n))} {L L' ρ ρ' : ℝ}
    {b c : EuclideanSpace ℝ (Fin n)}
    {R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {rh rv : ℝ}
    (h : section5_uh_face_chart B L ρ b c R q rh rv) (hL : L ≤ L') (hρ : ρ' ≤ ρ) :
    section5_uh_face_chart B L' ρ' b c R q rh rv :=
  ⟨h.1, h.2.1, fun y hy => ⟨(h.2.2.1 y hy).1, (h.2.2.1 y hy).2.trans hL⟩, h.2.2.2.1, h.2.2.2.2.1,
    fun p hp => h.2.2.2.2.2 p (Metric.ball_subset_ball hρ hp)⟩

/-- Uniform charts for all translates of `B`, for every smaller radius and larger slope bound. -/
theorem section5_uh_face_charts_translates (σ : ℝ≥0) (B : Set (EuclideanSpace ℝ (Fin n)))
    (hB : Bornology.IsBounded B)
    (hB_c2σ : ∀ x ∈ frontier B,
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ B ↔ q.val y < z)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ L' ρ' : ℝ, L ≤ L' → ρ' ≤ ρ →
      ∀ (t : EuclideanSpace ℝ (Fin n)), ∀ b ∈ frontier ((fun x => x + t) '' B),
      ∃ (c : EuclideanSpace ℝ (Fin n))
        (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
        (q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (rh rv : ℝ),
        section5_uh_face_chart ((fun x => x + t) '' B) L' ρ' b c R q rh rv := by
  obtain ⟨ρ, hρ, L, hL, hch⟩ := section5_uh_face_chart_cover σ B hB hB_c2σ
  refine ⟨ρ, hρ, L, hL, fun L' ρ' hLL hρρ t b hb => ?_⟩
  have hfr : frontier ((fun x => x + t) '' B) = (fun x => x + t) '' frontier B :=
    ((Homeomorph.addRight t).image_frontier B).symm
  rw [hfr] at hb
  obtain ⟨b₀, hb₀, rfl⟩ := hb
  obtain ⟨c, R, q, rh, rv, h⟩ := hch b₀ hb₀
  exact ⟨c + t, R, q, rh, rv, section5_uh_face_chart_mono (section5_uh_face_chart_translate t h) hLL hρρ⟩

/-- Uniform charts for both inclusions of every rigid placement. -/
theorem section5_uh_face_charts_config (σ : ℝ≥0) (B : Fin 2 → Set (EuclideanSpace ℝ (Fin n)))
    (hB : ∀ i, Bornology.IsBounded (B i))
    (hB_c2σ : ∀ i, ∀ x ∈ frontier (B i),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ B i ↔ q.val y < z)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ (a : EuclideanSpace ℝ (Fin n))
      (s : Fin 2 → EuclideanSpace ℝ (Fin n)) (D : Fin 2 → Set (EuclideanSpace ℝ (Fin n))),
      (∀ i, D i = (fun x => a + x + s i) '' B i) →
      ∀ i, ∀ b ∈ frontier (D i), ∃ (c : EuclideanSpace ℝ (Fin n))
        (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
        (q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (rh rv : ℝ),
        section5_uh_face_chart (D i) L ρ b c R q rh rv := by
  obtain ⟨ρ0, hρ0, L0, hL0, h0⟩ := section5_uh_face_charts_translates σ (B 0) (hB 0) (hB_c2σ 0)
  obtain ⟨ρ1, hρ1, L1, hL1, h1⟩ := section5_uh_face_charts_translates σ (B 1) (hB 1) (hB_c2σ 1)
  refine ⟨min ρ0 ρ1, lt_min hρ0 hρ1, max L0 L1, le_max_of_le_left hL0, fun a s D hD => ?_⟩
  have hDi : ∀ i, D i = (fun x => x + (a + s i)) '' B i := by
    intro i; rw [hD i]; congr 1; funext x; abel
  refine Fin.forall_fin_two.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rw [hDi 0] at hb ⊢
    exact h0 _ _ (le_max_left _ _) (min_le_left _ _) _ b hb
  · rw [hDi 1] at hb ⊢
    exact h1 _ _ (le_max_right _ _) (min_le_right _ _) _ b hb

end PaperFormalization.Internal
