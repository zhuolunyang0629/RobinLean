module

public import PaperFormalization.Internal.Section5UHFaceDepth
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Lemma 5.5, face step: chart coordinates, collar membership and the pair bound -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal

namespace PaperFormalization.Internal

variable {n : ℕ}

/-- Chart coordinates are `1`-Lipschitz. -/
theorem section5_uh_face_coord_dist
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (c p p' : EuclideanSpace ℝ (Fin n)) :
    ‖(R (p - c)).fst - (R (p' - c)).fst‖ ≤ dist p p' ∧
      |(R (p - c)).snd - (R (p' - c)).snd| ≤ dist p p' := by
  have e1 : (R (p - c)).fst - (R (p' - c)).fst = (R (p - p')).fst := by
    rw [← section5CFst_apply, ← section5CFst_apply, ← section5CFst_apply, ← map_sub]
    congr 1; abel
  have e2 : (R (p - c)).snd - (R (p' - c)).snd = (R (p - p')).snd := by
    rw [← section5CSnd_apply, ← section5CSnd_apply, ← section5CSnd_apply, ← map_sub]
    congr 1; abel
  rw [e1, e2, dist_eq_norm]
  have h1 := WithLp.norm_fst_le (x := R (p - p'))
  have h2 := WithLp.norm_snd_le (x := R (p - p'))
  rw [LinearIsometryEquiv.norm_map] at h1 h2
  rw [Real.norm_eq_abs] at h2
  exact ⟨h1, h2⟩

/-- Shallow chart points are in `U` and in `W`. -/
theorem section5_uh_face_collar {D D' Ω U W : Set (EuclideanSpace ℝ (Fin n))} {L ρ : ℝ}
    {b c : EuclideanSpace ℝ (Fin n)}
    {R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {rh rv : ℝ}
    (hch : section5_uh_face_chart D L ρ b c R q rh rv)
    (hΩ : IsOpen Ω) (hDΩ : D ⊆ Ω) {ρc : ℝ} (hρc : 1 < ρc)
    (hcl : ∀ x ∈ D, ∀ y ∈ frontier Ω, ρc ≤ dist x y)
    {ε : ℝ} (hgap : ∀ x ∈ D, ∀ y ∈ D', ε ≤ dist x y) {δ : ℝ}
    (hUdef : ∀ p ∈ Ω, p ∉ closure D → p ∉ closure D' → p ∈ U)
    (hW : ∀ p ∈ U, (∃ d ∈ D, dist p d < δ) → p ∈ W) :
    ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) rh,
      ∀ τ ∈ Set.Ioo 0 (min (min ε δ) (min 1 (rv / 4))),
        section5_uh_face_cpt c R q y τ ∈ U ∧ section5_uh_face_cpt c R q y τ ∈ W := by
  intro y hy τ hτ
  have h := section5_uh_face_depth_mem hch hΩ hDΩ hρc hcl hgap (by simpa using hy) hτ.1
    (hτ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    (hτ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    (hτ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    (hτ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hU := hUdef _ h.1 h.2.1 h.2.2.1
  exact ⟨hU, hW _ hU h.2.2.2⟩

/-- A frontier point near the chart centre is the chart point at depth `0`. -/
theorem section5_uh_face_frontier_cpt {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D) {L ρ : ℝ}
    {b c : EuclideanSpace ℝ (Fin n)}
    {R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {rh rv : ℝ}
    (hch : section5_uh_face_chart D L ρ b c R q rh rv) {x : EuclideanSpace ℝ (Fin n)}
    (hxb : x ∈ Metric.ball b ρ) (hx : x ∈ frontier D) :
    (R (x - c)).fst ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) rh ∧
      section5_uh_face_cpt c R q (R (x - c)).fst 0 = x := by
  have hs := (section5_uh_face_chart_side hD hch hxb).2 hx
  have hb := hch.2.2.2.2.2 x hxb
  refine ⟨by rw [mem_ball_zero_iff]; linarith [hb.1, hch.1], ?_⟩
  rw [section5_uh_face_cpt, sub_zero, ← hs, section5_uh_face_decomp]

/-- A point near `x ∈ ∂D` outside `closure D` is a chart point at a small positive depth. -/
theorem section5_uh_face_near_repr {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D) {L ρ : ℝ}
    {c x : EuclideanSpace ℝ (Fin n)}
    {R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {rh rv : ℝ}
    (hch : section5_uh_face_chart D L ρ x c R q rh rv) (hρ : 0 < ρ) (hx : x ∈ frontier D)
    {p : EuclideanSpace ℝ (Fin n)} (hp : dist p x < ρ) (hpD : p ∉ closure D) :
    ∃ y τ, y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) rh ∧ 0 < τ ∧
      τ ≤ (L + 1) * dist p x ∧ ‖y - (R (x - c)).fst‖ ≤ dist p x ∧ section5_uh_face_cpt c R q y τ = p := by
  have hfx := section5_uh_face_frontier_cpt hD hch (Metric.mem_ball_self hρ) hx
  have hsx := (section5_uh_face_chart_side hD hch (Metric.mem_ball_self hρ)).2 hx
  have hpb : p ∈ Metric.ball x ρ := hp
  have hsp := (section5_uh_face_chart_side hD hch hpb).1 hpD
  have hb := hch.2.2.2.2.2 p hpb
  have hyp : (R (p - c)).fst ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) rh := by
    rw [mem_ball_zero_iff]; linarith [hb.1, hch.1]
  have hcd := section5_uh_face_coord_dist R c p x
  have hlip := section5_uh_face_chart_lip hch hyp hfx.1
  refine ⟨(R (p - c)).fst, q (R (p - c)).fst - (R (p - c)).snd, hyp, by linarith, ?_, hcd.1, ?_⟩
  · have h1 := le_abs_self (q (R (p - c)).fst - q (R (x - c)).fst)
    have h2 := neg_abs_le ((R (p - c)).snd - (R (x - c)).snd)
    have h3 : L * ‖(R (p - c)).fst - (R (x - c)).fst‖ ≤ L * dist p x :=
      mul_le_mul_of_nonneg_left hcd.1 (le_trans (norm_nonneg _) ((hch.2.2.1 _ hyp).2))
    linarith [hcd.2]
  · rw [section5_uh_face_cpt, sub_sub_cancel, section5_uh_face_decomp]

/-- The arithmetic of the pair bound. -/
theorem section5_uh_face_pair_arith {β : ℝ≥0} (hβ1 : β ≤ 1) {K₁ K₂ L ρ m d : ℝ} (hK₁ : 0 ≤ K₁)
    (hK₂ : 0 ≤ K₂) (hL : 0 ≤ L) (hm : 0 ≤ m) (hmd : m ≤ d) (hdρ : d < ρ) :
    2 * K₁ * ((1 + L) * m) + K₂ * ((1 + L) * m) ^ (β : ℝ) ≤
      (2 * K₁ * (1 + L) * ρ ^ (1 - (β : ℝ)) + K₂ * (1 + L) ^ (β : ℝ)) * d ^ (β : ℝ) := by
  have hd : 0 ≤ d := hm.trans hmd
  have hβ1' : (β : ℝ) ≤ 1 := by exact_mod_cast hβ1
  have hsplit : d = d ^ (β : ℝ) * d ^ (1 - (β : ℝ)) := by
    rw [← Real.rpow_add' hd (by norm_num : (β : ℝ) + (1 - (β : ℝ)) ≠ 0)]
    norm_num
  have hpow : d ^ (1 - (β : ℝ)) ≤ ρ ^ (1 - (β : ℝ)) :=
    Real.rpow_le_rpow hd hdρ.le (by linarith)
  have hdβ : 0 ≤ d ^ (β : ℝ) := Real.rpow_nonneg hd _
  have h1 : 2 * K₁ * ((1 + L) * m) ≤ 2 * K₁ * (1 + L) * ρ ^ (1 - (β : ℝ)) * d ^ (β : ℝ) := by
    have : (1 + L) * m ≤ (1 + L) * (d ^ (β : ℝ) * ρ ^ (1 - (β : ℝ))) := by
      refine mul_le_mul_of_nonneg_left (hmd.trans ?_) (by linarith)
      calc d = d ^ (β : ℝ) * d ^ (1 - (β : ℝ)) := hsplit
        _ ≤ d ^ (β : ℝ) * ρ ^ (1 - (β : ℝ)) := mul_le_mul_of_nonneg_left hpow hdβ
    calc 2 * K₁ * ((1 + L) * m) ≤ 2 * K₁ * ((1 + L) * (d ^ (β : ℝ) * ρ ^ (1 - (β : ℝ)))) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = _ := by ring
  have h2 : K₂ * ((1 + L) * m) ^ (β : ℝ) ≤ K₂ * (1 + L) ^ (β : ℝ) * d ^ (β : ℝ) := by
    rw [mul_assoc, ← Real.mul_rpow (x := 1 + L) (y := d) (by linarith) hd]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left hmd (by linarith)) β.coe_nonneg) hK₂
  linarith

end PaperFormalization.Internal
