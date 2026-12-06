module

public import PaperFormalization.Internal.Section8StepWGFibre

/-! # STEPW-G (Section 8): the remainder in the first-order mode (`σ' ≤ 2s`, no shift)

With `ℓ = 0`, the remainder `μ⁻¹(G̃₂ + extra)` is `O(‖t‖)` (`|extra| ≤ 2K/γ₀² · ‖t‖ · K` by the
Lipschitz bound of `Γᵢ⁻¹`), and `‖t‖ ≤ R₀^{2s−σ'} ‖t‖^{1+σ'−2s}` since `σ' ≤ 2s`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Internal.A52

/-- The extra coefficient is `O(‖t‖)`. -/
theorem section8_stepwg_coeff_le {d : ℕ} {R γ₀ K : ℝ} {Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hγ₀ : 0 < γ₀) (hB : s8FaceBonding R γ₀ K Γ) {t : EuclideanSpace ℝ (Fin d)}
    (ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    |(Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹| ≤ 2 * K / γ₀ ^ 2 * ‖t‖ := by
  have h0R : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg t) (mem_ball_zero_iff.1 ht))
  have hc : ∀ i, |(Γ i t)⁻¹ - (Γ i 0)⁻¹| ≤ K * ‖t‖ / γ₀ ^ 2 := fun i =>
    section8_stepwg_inv_sub_le hγ₀ ((hB i).1 t ht).1 ((hB i).1 0 h0R).1
      (section8_stepwg_face_lip hB i ht)
  have e : (Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹ =
      ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹) + ((Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) := by ring
  rw [e]
  calc _ ≤ K * ‖t‖ / γ₀ ^ 2 + K * ‖t‖ / γ₀ ^ 2 := (abs_add_le _ _).trans (add_le_add (hc 0) (hc 1))
    _ = 2 * K / γ₀ ^ 2 * ‖t‖ := by ring

/-- The first-order-mode remainder bound (`p = 0`). -/
theorem section8_stepwg_rem_first {n : ℕ} {μ R₀ γ₀ γbar C₆ K κ₂ ε σ' s : ℝ} {β : ℝ≥0}
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hγ₀ : 0 < γ₀) (hC₆ : 0 ≤ C₆) (hK : 0 ≤ K) (hκK : κ₂ ≤ K)
    (hσ'0 : 0 < σ') (hσs : σ' ≤ 2 * s) (hs1 : s ≤ 1 / 2) (hε : 0 < ε)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hδ : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, 0 ≤ h 0 t - h 1 t)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hVbd : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ h 0 R₀, |V x| ≤ K)
    (Γ : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hB : s8FaceBonding R₀ γ₀ K Γ) :
    ∀ u G₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      u =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2))]
        (fun t => (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
          (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))))) →
      (∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2)),
        (μ * γbar ≠ 1 → |G₂ t| ≤ C₆ * ‖t‖ ^ (1 + (β : ℝ))) ∧ (μ * γbar = 1 → |G₂ t| ≤ κ₂ * ‖t‖)) →
      ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2)),
        |μ⁻¹ * (G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * u t) -
          (2 - 2 * (μ * γbar)⁻¹) * inner ℝ (0 : EuclideanSpace ℝ (Fin (n - 1))) t| ≤
        μ⁻¹ * (C₆ * R₀ ^ ((1 + (β : ℝ)) - (1 + σ' - 2 * s)) +
          K * R₀ ^ ((1 : ℝ) - (1 + σ' - 2 * s)) +
          2 * K / γ₀ ^ 2 * K * R₀ ^ ((1 : ℝ) - (1 + σ' - 2 * s))) * ‖t‖ ^ (1 + σ' - 2 * s) := by
  intro u G₂ hu hG
  filter_upwards [hu, hG, ae_restrict_mem (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin (n - 1))))
    (ε := R₀ / 2))] with t hut hGt htB
  have htR2 : ‖t‖ < R₀ / 2 := mem_ball_zero_iff.1 htB
  have htR : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀ :=
    mem_ball_zero_iff.2 (by linarith)
  have hr0 := norm_nonneg t
  have hb : 0 < 1 + σ' - 2 * s := by linarith
  have hrb : ∀ a' : ℝ, 1 + σ' - 2 * s ≤ a' →
      ‖t‖ ^ a' ≤ R₀ ^ (a' - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s) := fun a' ha' =>
    section8_stepwg_rpow_le_mul hr0 (by linarith) hb ha'
  have hr1 : ‖t‖ ≤ R₀ ^ ((1 : ℝ) - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s) := by
    have := hrb 1 (by linarith)
    rwa [Real.rpow_one] at this
  have hu' : |u t| ≤ K := by
    rw [hut]
    exact section8_stepwg_avg_le hε h a Q V hVbd (hδ t htR) (mem_ball_zero_iff.1 htR)
  have hcs := section8_stepwg_coeff_le hγ₀ hB htR
  have hP : 0 ≤ R₀ ^ ((1 : ℝ) - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s) := by positivity
  have hP' : 0 ≤ R₀ ^ ((1 + (β : ℝ)) - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s) := by positivity
  have hG2 : |G₂ t| ≤ C₆ * (R₀ ^ ((1 + (β : ℝ)) - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s)) +
      K * (R₀ ^ ((1 : ℝ) - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s)) := by
    have hA0 := mul_nonneg hC₆ hP'
    have hB0 := mul_nonneg hK hP
    by_cases hres : μ * γbar = 1
    · have h1 := hGt.2 hres
      have h2 : κ₂ * ‖t‖ ≤ K * (R₀ ^ ((1 : ℝ) - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s)) :=
        mul_le_mul hκK hr1 hr0 hK
      linarith
    · have h1 := hGt.1 hres
      have h2 : C₆ * ‖t‖ ^ (1 + (β : ℝ)) ≤
          C₆ * (R₀ ^ ((1 + (β : ℝ)) - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s)) :=
        mul_le_mul_of_nonneg_left (hrb _ (by have := β.coe_nonneg; linarith)) hC₆
      linarith
  have hK2 : 0 ≤ 2 * K / γ₀ ^ 2 := div_nonneg (by linarith) (by positivity)
  have hcu : |((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * u t| ≤
      2 * K / γ₀ ^ 2 * K * (R₀ ^ ((1 : ℝ) - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s)) := by
    rw [abs_mul]
    calc _ ≤ (2 * K / γ₀ ^ 2 * ‖t‖) * K :=
          mul_le_mul hcs hu' (abs_nonneg _) (mul_nonneg hK2 hr0)
      _ = 2 * K / γ₀ ^ 2 * K * ‖t‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr1 (mul_nonneg hK2 hK)
  rw [inner_zero_left, mul_zero, sub_zero, abs_mul, abs_of_pos (inv_pos.2 hμ)]
  calc μ⁻¹ * |G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * u t|
      ≤ μ⁻¹ * (|G₂ t| + |((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * u t|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (inv_nonneg.2 hμ.le)
    _ ≤ μ⁻¹ * (C₆ * (R₀ ^ ((1 + (β : ℝ)) - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s)) +
        K * (R₀ ^ ((1 : ℝ) - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s)) +
        2 * K / γ₀ ^ 2 * K * (R₀ ^ ((1 : ℝ) - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s))) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hμ.le)
    _ = _ := by ring

end PaperFormalization.Internal

end
