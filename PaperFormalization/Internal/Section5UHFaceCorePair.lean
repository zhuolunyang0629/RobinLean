module

public import PaperFormalization.Internal.Section5UHFaceCore
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Face step of Lemma 5.5: the pair bound and the Cauchy property at `∂D`

Hypotheses (shared): `D ⊆ Ω` open with clearance `ρc > 1`, gap `ε` to `D'`, exterior set `U`, collar `W`
(points of `U` within `δ` of `D`), uniform charts of `∂D` (radius `ρ`, slope `L`), and `v` differentiable on `W`
with `‖Dv‖ ≤ K₁` on `W \ G` and a `β`-Hölder bound `K₂` on `W ∩ G` (`G` closed). -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal

namespace PaperFormalization.Internal

variable {n : ℕ}

/-- A positive `ℓ₀` with `2 K₁ ℓ + K₂ ℓ^β < ζ` for `0 ≤ ℓ < ℓ₀`. -/
theorem section5_uh_face_small {β : ℝ≥0} (hβ : 0 < β) {K₁ K₂ ζ : ℝ} (hζ : 0 < ζ) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < ℓ₀ → 2 * K₁ * ℓ + K₂ * ℓ ^ (β : ℝ) < ζ := by
  have hc : Continuous (fun ℓ : ℝ => 2 * K₁ * ℓ + K₂ * ℓ ^ (β : ℝ)) :=
    (continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr β.coe_nonneg))
  have h0 : 2 * K₁ * 0 + K₂ * (0 : ℝ) ^ (β : ℝ) = 0 := by
    rw [Real.zero_rpow (x := (β : ℝ)) (by exact_mod_cast hβ.ne')]; ring
  have h := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) ζ hζ
  refine ⟨h.choose, h.choose_spec.1, fun ℓ hℓ hlt => ?_⟩
  have := h.choose_spec.2 (x := ℓ) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hℓ]; exact hlt)
  rw [Real.dist_eq, h0, sub_zero] at this
  exact (le_abs_self _).trans_lt this

variable {D D' Ω U W G : Set (EuclideanSpace ℝ (Fin n))} {ρc ε δ ρ L K₁ K₂ : ℝ} {β : ℝ≥0}
  {v : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The pair bound at `∂D`. -/
theorem section5_uh_face_pair (hD : IsOpen D) (hΩ : IsOpen Ω) (hDΩ : D ⊆ Ω) (hρc : 1 < ρc)
    (hcl : ∀ x ∈ D, ∀ y ∈ frontier Ω, ρc ≤ dist x y) (hε : 0 < ε)
    (hgap : ∀ x ∈ D, ∀ y ∈ D', ε ≤ dist x y) (hδ : 0 < δ)
    (hUdef : ∀ p ∈ Ω, p ∉ closure D → p ∉ closure D' → p ∈ U)
    (hW : ∀ p ∈ U, (∃ d ∈ D, dist p d < δ) → p ∈ W)
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hcharts : ∀ b ∈ frontier D, ∃ (c : EuclideanSpace ℝ (Fin n))
      (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (rh rv : ℝ), section5_uh_face_chart D L ρ b c R q rh rv)
    (hβ1 : β ≤ 1) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hv : ∀ x ∈ W, DifferentiableAt ℝ v x) (hgrad : ∀ x ∈ W, x ∉ G → ‖fderiv ℝ v x‖ ≤ K₁)
    (hhol : ∀ x ∈ W, x ∈ G → ∀ y ∈ W, y ∈ G → |v x - v y| ≤ K₂ * ‖x - y‖ ^ (β : ℝ))
    (hGc : IsClosed G) :
    ∀ x ∈ frontier D, ∀ x' ∈ frontier D, dist x x' < ρ → ∀ θ > 0, ∃ y ∈ U, ∃ y' ∈ U,
      dist y x < θ ∧ dist y' x' < θ ∧
      |v y - v y'| ≤ (2 * K₁ * (1 + L) * ρ ^ (1 - (β : ℝ)) + K₂ * (1 + L) ^ (β : ℝ)) *
        dist x x' ^ (β : ℝ) := by
  intro x hx x' hx' hxx' θ hθ
  obtain ⟨c, R, q, rh, rv, hch⟩ := hcharts x hx
  have hfx := section5_uh_face_frontier_cpt hD hch (Metric.mem_ball_self hρ) hx
  have hfx' := section5_uh_face_frontier_cpt hD hch
    (by rw [Metric.mem_ball, dist_comm]; exact hxx') hx'
  have hrv := hch.2.1
  set τ₀ : ℝ := min (min ε δ) (min 1 (rv / 4)) with hτ₀
  have hτ₀0 : 0 < τ₀ := lt_min (lt_min hε hδ) (lt_min one_pos (by linarith))
  set τ : ℝ := min (θ / 2) (τ₀ / 2) with hτ
  have hτI : τ ∈ Set.Ioo 0 τ₀ :=
    ⟨lt_min (half_pos hθ) (half_pos hτ₀0), (min_le_right _ _).trans_lt (half_lt_self hτ₀0)⟩
  have hτθ : τ < θ := (min_le_left _ _).trans_lt (half_lt_self hθ)
  have hcol := section5_uh_face_collar hch hΩ hDΩ hρc hcl hgap hUdef hW
  have hdist : ∀ y : EuclideanSpace ℝ (Fin (n - 1)),
      dist (section5_uh_face_cpt c R q y τ) (section5_uh_face_cpt c R q y 0) < θ := fun y => by
    rw [section5_uh_face_cpt_dist, sub_zero, abs_of_pos hτI.1]; exact hτθ
  refine ⟨_, (hcol _ hfx.1 τ hτI).1, _, (hcol _ hfx'.1 τ hτI).1, ?_, ?_, ?_⟩
  · have := hdist (R (x - c)).fst; rwa [hfx.2] at this
  · have := hdist (R (x' - c)).fst; rwa [hfx'.2] at this
  · have h := section5_uh_face_chart_estimate c R hL (fun y hy => (hch.2.2.1 y hy).1)
      (fun y hy => (hch.2.2.1 y hy).2) hK₁ hK₂ hv hgrad hhol hGc (fun y hy τ hτ => (hcol y hy τ hτ).2)
      hfx'.1 hfx.1 hτI hτI
    simp only [sub_self, abs_zero, add_zero] at h
    exact h.trans (section5_uh_face_pair_arith hβ1 hK₁ hK₂ hL (norm_nonneg _)
      (section5_uh_face_coord_dist R c x x').1 hxx')

/-- `v` is Cauchy along `U` at every point of `∂D`. -/
theorem section5_uh_face_cauchy (hD : IsOpen D) (hΩ : IsOpen Ω) (hDΩ : D ⊆ Ω) (hρc : 1 < ρc)
    (hcl : ∀ x ∈ D, ∀ y ∈ frontier Ω, ρc ≤ dist x y) (hε : 0 < ε)
    (hgap : ∀ x ∈ D, ∀ y ∈ D', ε ≤ dist x y) (hδ : 0 < δ)
    (hUdef : ∀ p ∈ Ω, p ∉ closure D → p ∉ closure D' → p ∈ U) (hUD : ∀ p ∈ U, p ∉ closure D)
    (hW : ∀ p ∈ U, (∃ d ∈ D, dist p d < δ) → p ∈ W)
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hcharts : ∀ b ∈ frontier D, ∃ (c : EuclideanSpace ℝ (Fin n))
      (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (rh rv : ℝ), section5_uh_face_chart D L ρ b c R q rh rv)
    (hβ : 0 < β) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hv : ∀ x ∈ W, DifferentiableAt ℝ v x) (hgrad : ∀ x ∈ W, x ∉ G → ‖fderiv ℝ v x‖ ≤ K₁)
    (hhol : ∀ x ∈ W, x ∈ G → ∀ y ∈ W, y ∈ G → |v x - v y| ≤ K₂ * ‖x - y‖ ^ (β : ℝ))
    (hGc : IsClosed G) :
    ∀ x ∈ frontier D, x ∈ closure U ∧ ∀ ζ > 0, ∃ θ > 0, ∀ y ∈ U, ∀ y' ∈ U, dist y x < θ →
      dist y' x < θ → |v y - v y'| < ζ := by
  intro x hx
  obtain ⟨c, R, q, rh, rv, hch⟩ := hcharts x hx
  have hfx := section5_uh_face_frontier_cpt hD hch (Metric.mem_ball_self hρ) hx
  have hrv := hch.2.1
  set τ₀ : ℝ := min (min ε δ) (min 1 (rv / 4)) with hτ₀
  have hτ₀0 : 0 < τ₀ := lt_min (lt_min hε hδ) (lt_min one_pos (by linarith))
  have hcol := section5_uh_face_collar hch hΩ hDΩ hρc hcl hgap hUdef hW
  refine ⟨Metric.mem_closure_iff.2 fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · set τ : ℝ := min (ζ / 2) (τ₀ / 2) with hτ
    have hτI : τ ∈ Set.Ioo 0 τ₀ :=
      ⟨lt_min (half_pos hζ) (half_pos hτ₀0), (min_le_right _ _).trans_lt (half_lt_self hτ₀0)⟩
    refine ⟨_, (hcol _ hfx.1 τ hτI).1, ?_⟩
    have hd := section5_uh_face_cpt_dist c R q (R (x - c)).fst 0 τ
    rw [hfx.2, zero_sub, abs_neg, abs_of_pos hτI.1] at hd
    rw [hd]
    exact (min_le_left _ _).trans_lt (half_lt_self hζ)
  · obtain ⟨ℓ₀, hℓ₀, hsmall⟩ := section5_uh_face_small (K₁ := K₁) (K₂ := K₂) hβ hζ
    have hL1 : 0 < L + 1 := by linarith
    set θ : ℝ := min ρ (min (τ₀ / (2 * (L + 1))) (ℓ₀ / (8 * (L + 1)))) with hθ
    have hθ0 : 0 < θ := lt_min hρ (lt_min (by positivity) (by positivity))
    have hθρ : θ ≤ ρ := min_le_left _ _
    have hθτ : (L + 1) * θ ≤ τ₀ / 2 := by
      calc (L + 1) * θ ≤ (L + 1) * (τ₀ / (2 * (L + 1))) := mul_le_mul_of_nonneg_left
            ((min_le_right _ _).trans (min_le_left _ _)) hL1.le
        _ = τ₀ / 2 := by field_simp
    have hθℓ : (L + 1) * θ ≤ ℓ₀ / 8 := by
      calc (L + 1) * θ ≤ (L + 1) * (ℓ₀ / (8 * (L + 1))) := mul_le_mul_of_nonneg_left
            ((min_le_right _ _).trans (min_le_right _ _)) hL1.le
        _ = ℓ₀ / 8 := by field_simp
    refine ⟨θ, hθ0, fun p hp p' hp' hpx hp'x => ?_⟩
    obtain ⟨y, τ, hy, hτ, hτb, hyx, hpe⟩ :=
      section5_uh_face_near_repr hD hch hρ hx (hpx.trans_le hθρ) (hUD p hp)
    obtain ⟨y', τ', hy', hτ', hτb', hyx', hpe'⟩ :=
      section5_uh_face_near_repr hD hch hρ hx (hp'x.trans_le hθρ) (hUD p' hp')
    have hτθ : τ ≤ (L + 1) * θ := hτb.trans (mul_le_mul_of_nonneg_left hpx.le hL1.le)
    have hτθ' : τ' ≤ (L + 1) * θ := hτb'.trans (mul_le_mul_of_nonneg_left hp'x.le hL1.le)
    have hτI : τ ∈ Set.Ioo 0 τ₀ := ⟨hτ, by linarith⟩
    have hτI' : τ' ∈ Set.Ioo 0 τ₀ := ⟨hτ', by linarith⟩
    have h := section5_uh_face_chart_estimate c R hL (fun y hy => (hch.2.2.1 y hy).1)
      (fun y hy => (hch.2.2.1 y hy).2) hK₁ hK₂ hv hgrad hhol hGc (fun y hy τ hτ => (hcol y hy τ hτ).2)
      hy' hy hτI' hτI
    rw [hpe, hpe'] at h
    refine h.trans_lt (hsmall _ (by positivity) ?_)
    have hyy : ‖y - y'‖ ≤ 2 * θ := by
      have := norm_sub_le (y - (R (x - c)).fst) (y' - (R (x - c)).fst)
      rw [sub_sub_sub_cancel_right] at this
      linarith
    have hττ : |τ - τ'| ≤ 2 * ((L + 1) * θ) := by
      rw [abs_le]; constructor <;> linarith
    nlinarith

end PaperFormalization.Internal
