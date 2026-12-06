module

public import PaperFormalization.Internal.Section8StepWGFirst
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Tactic.LinearCombination

/-! # STEPW-G (Section 8): the remainder in the corrected mode (`μγ̄ ≠ 1`, `s < 1/2`)

The corrector gradient is `p = (2μ − 2/γ̄)⁻¹ b(0) · ∇c(0)` with `c = Σᵢ (Γᵢ⁻¹ − Γᵢ(0)⁻¹)`,
`∇c(0) = −Σᵢ Γᵢ(0)⁻² ∇Γᵢ(0)` and `b(0)` the continuous fibre average at the origin.
Then `(2 − 2(μγ̄)⁻¹)⟨p, t⟩ = μ⁻¹ b(0) ⟨∇c(0), t⟩`, and the remainder
`μ⁻¹(G̃₂ + (c − ⟨∇c(0),·⟩) u + ⟨∇c(0), t⟩ (u − b(0)))` is `O(‖t‖^{1+β} + ‖t‖² + ‖t‖^{2−2s})`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Internal.A52

/-- Second-order remainder of the extra coefficient. -/
theorem section8_stepwg_coeff_taylor {d : ℕ} {R γ₀ K : ℝ}
    {Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} (hγ₀ : 0 < γ₀) (hB : s8FaceBonding R γ₀ K Γ)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    |(Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹ -
      (-(((Γ 0 0)⁻¹ ^ 2) • fderiv ℝ (Γ 0) 0 + ((Γ 1 0)⁻¹ ^ 2) • fderiv ℝ (Γ 1) 0)) t| ≤
      2 * (K / γ₀ ^ 2 + K * K / γ₀ ^ 3) * ‖t‖ ^ 2 := by
  have h0R : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg t) (mem_ball_zero_iff.1 ht))
  have hT : ∀ i, |(Γ i t)⁻¹ - (Γ i 0)⁻¹ + (Γ i 0)⁻¹ ^ 2 * fderiv ℝ (Γ i) 0 t| ≤
      K * ‖t‖ * ‖t‖ / γ₀ ^ 2 + K * ‖t‖ * (K * ‖t‖) / γ₀ ^ 3 := by
    intro i
    have hD : |fderiv ℝ (Γ i) 0 t| ≤ K * ‖t‖ := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (Γ i) 0).le_opNorm t).trans
        (mul_le_mul_of_nonneg_right ((hB i).2.2.1 0 h0R) (norm_nonneg _))
    exact section8_stepwg_inv_taylor_alg hγ₀ ((hB i).1 t ht).1 ((hB i).1 0 h0R).1
      (section8_stepwg_face_lip hB i ht) (section8_stepwg_face_taylor hB i ht) hD
  simp only [_root_.neg_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have e : (Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹ -
      -((Γ 0 0)⁻¹ ^ 2 * fderiv ℝ (Γ 0) 0 t + (Γ 1 0)⁻¹ ^ 2 * fderiv ℝ (Γ 1) 0 t) =
      ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 0 0)⁻¹ ^ 2 * fderiv ℝ (Γ 0) 0 t) +
      ((Γ 1 t)⁻¹ - (Γ 1 0)⁻¹ + (Γ 1 0)⁻¹ ^ 2 * fderiv ℝ (Γ 1) 0 t) := by ring
  rw [e]
  calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hT 0) (hT 1))
    _ = 2 * (K / γ₀ ^ 2 + K * K / γ₀ ^ 3) * ‖t‖ ^ 2 := by ring

/-- The corrected-mode remainder bound: existence of the corrector gradient `p`. -/
theorem section8_stepwg_rem_corr (hS2 : section8_stepwg_fibre_path_statement)
    {n : ℕ} {μ R₀ γ₀ γbar C₆ K κ₂ ε σ' s Λh : ℝ} {β : ℝ≥0}
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hγ₀ : 0 < γ₀) (hC₆ : 0 ≤ C₆) (hK : 0 ≤ K) (hΛh : 0 ≤ Λh)
    (hσ'0 : 0 < σ') (hσ'1 : σ' ≤ 1) (hσβ : σ' ≤ (β : ℝ) + 2 * s) (hs0 : 0 ≤ s) (hs2 : s < 1 / 2)
    (hε : 0 < ε) (hμγ : μ * γbar ≠ 1)
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (hdh : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      ‖fderiv ℝ (h i).val t‖ ≤ Λh)
    (hδ : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      0 ≤ (h 0).val t - (h 1).val t)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hVd : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
      DifferentiableAt ℝ V x)
    (hgrad : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
      ‖fderiv ℝ V x‖ ≤ K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-s))
    (hVbd : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀, |V x| ≤ K)
    (Γ : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hB : s8FaceBonding R₀ γ₀ K Γ) :
    ∃ p : EuclideanSpace ℝ (Fin (n - 1)), ‖p‖ ≤ |(2 * μ - 2 * γbar⁻¹)⁻¹| * K * (2 * K / γ₀ ^ 2) ∧
    ∀ u G₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      u =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2))]
        (fun t => (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
          (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε))))) →
      (∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2)),
        (μ * γbar ≠ 1 → |G₂ t| ≤ C₆ * ‖t‖ ^ (1 + (β : ℝ))) ∧ (μ * γbar = 1 → |G₂ t| ≤ κ₂ * ‖t‖)) →
      ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2)),
        |μ⁻¹ * (G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * u t) -
          (2 - 2 * (μ * γbar)⁻¹) * inner ℝ p t| ≤
        μ⁻¹ * (C₆ * R₀ ^ ((1 + (β : ℝ)) - (1 + σ' - 2 * s)) +
          2 * (K / γ₀ ^ 2 + K * K / γ₀ ^ 3) * K * R₀ ^ ((2 : ℝ) - (1 + σ' - 2 * s)) +
          2 * K / γ₀ ^ 2 * ((1 + Λh) / (1 - 2 * s) * K) * R₀ ^ ((2 - 2 * s) - (1 + σ' - 2 * s))) *
          ‖t‖ ^ (1 + σ' - 2 * s) := by
  have h0R : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀ := Metric.mem_ball_self hR₀
  obtain ⟨b₀, hb₀d⟩ : ∃ b₀ : ℝ, b₀ = (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
      ((0 : EuclideanSpace ℝ (Fin (n - 1))),
        -ε / 2 + (h 1).val 0 + (ε + (h 0).val 0 - (h 1).val 0) * (z + ε) / (2 * ε)))) := ⟨_, rfl⟩
  obtain ⟨Lc, hLcd⟩ : ∃ Lc : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ,
      Lc = -(((Γ 0 0)⁻¹ ^ 2) • fderiv ℝ (Γ 0) 0 + ((Γ 1 0)⁻¹ ^ 2) • fderiv ℝ (Γ 1) 0) := ⟨_, rfl⟩
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = (2 * μ - 2 * γbar⁻¹)⁻¹ := ⟨_, rfl⟩
  have hb₀ : |b₀| ≤ K := by
    rw [hb₀d]
    exact section8_stepwg_avg_le hε (fun i => (h i).val) a Q V hVbd (hδ 0 h0R) (by simpa using hR₀)
  have hai : ∀ i, 0 ≤ (Γ i 0)⁻¹ ^ 2 ∧ (Γ i 0)⁻¹ ^ 2 ≤ 1 / γ₀ ^ 2 := fun i => by
    have hg := ((hB i).1 0 h0R).1
    refine ⟨by positivity, ?_⟩
    rw [inv_pow, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hγ₀.le hg 2)
  have hLc : ‖Lc‖ ≤ 2 * K / γ₀ ^ 2 := by
    rw [hLcd, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hai 0).1,
      abs_of_nonneg (hai 1).1]
    have hD : ∀ i, ‖fderiv ℝ (Γ i) 0‖ ≤ K := fun i => (hB i).2.2.1 0 h0R
    have hg : (0 : ℝ) ≤ 1 / γ₀ ^ 2 := by positivity
    calc _ ≤ 1 / γ₀ ^ 2 * K + 1 / γ₀ ^ 2 * K :=
          add_le_add (mul_le_mul (hai 0).2 (hD 0) (norm_nonneg _) hg)
            (mul_le_mul (hai 1).2 (hD 1) (norm_nonneg _) hg)
      _ = 2 * K / γ₀ ^ 2 := by ring
  have hne : 2 * μ - 2 * γbar⁻¹ ≠ 0 := by
    intro h0
    apply hμγ
    by_cases hγ0 : γbar = 0
    · rw [hγ0, inv_zero] at h0; linarith
    · have : μ = γbar⁻¹ := by linarith
      rw [this, inv_mul_cancel₀ hγ0]
  refine ⟨(κ * b₀) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n - 1)))).symm Lc, ?_, ?_⟩
  · rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_mul, ← hκd]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb₀ (abs_nonneg _)) hLc (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) hK)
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
  have hu' : |u t| ≤ K := by
    rw [hut]
    exact section8_stepwg_avg_le hε (fun i => (h i).val) a Q V hVbd (hδ t htR)
      (mem_ball_zero_iff.1 htR)
  have hub : |u t - b₀| ≤ (1 + Λh) / (1 - 2 * s) * K * ‖t‖ ^ (1 - 2 * s) := by
    rw [hut, hb₀d]
    exact section8_stepwg_avg_diff hS2 hR₀ hΛh hs0 hs2 hε hK h hdh hδ a Q V hVd hgrad hVbd htR2
  have hinner : inner ℝ ((κ * b₀) • (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin (n - 1)))).symm Lc) t = κ * b₀ * Lc t := by
    rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  have e1 : (2 - 2 * (μ * γbar)⁻¹) = μ⁻¹ * (2 * μ - 2 * γbar⁻¹) := by
    rw [mul_inv]; linear_combination (-2 : ℝ) * (inv_mul_cancel₀ hμ.ne')
  have hcoef : (2 - 2 * (μ * γbar)⁻¹) * (κ * b₀ * Lc t) = μ⁻¹ * (b₀ * Lc t) := by
    rw [e1, hκd]; linear_combination (μ⁻¹ * b₀ * Lc t) * (mul_inv_cancel₀ hne)
  have hG2 : |G₂ t| ≤ C₆ * (R₀ ^ ((1 + (β : ℝ)) - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s)) :=
    (hGt.1 hμγ).trans (mul_le_mul_of_nonneg_left (hrb _ (by linarith)) hC₆)
  have hT := section8_stepwg_coeff_taylor hγ₀ hB htR
  rw [← hLcd] at hT
  have hsq : ‖t‖ ^ 2 ≤ R₀ ^ ((2 : ℝ) - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s) := by
    rw [← Real.rpow_two]; exact hrb 2 (by linarith)
  have hK2 : 0 ≤ 2 * (K / γ₀ ^ 2 + K * K / γ₀ ^ 3) := by
    have : 0 ≤ K / γ₀ ^ 2 := div_nonneg hK (by positivity)
    have : 0 ≤ K * K / γ₀ ^ 3 := div_nonneg (mul_nonneg hK hK) (by positivity)
    linarith
  have h1 : |((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹ - Lc t) * u t| ≤
      2 * (K / γ₀ ^ 2 + K * K / γ₀ ^ 3) * K *
        (R₀ ^ ((2 : ℝ) - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s)) := by
    rw [abs_mul]
    calc _ ≤ 2 * (K / γ₀ ^ 2 + K * K / γ₀ ^ 3) * ‖t‖ ^ 2 * K :=
          mul_le_mul hT hu' (abs_nonneg _) (mul_nonneg hK2 (sq_nonneg _))
      _ = 2 * (K / γ₀ ^ 2 + K * K / γ₀ ^ 3) * K * ‖t‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (mul_nonneg hK2 hK)
  have hCH : 0 ≤ (1 + Λh) / (1 - 2 * s) := div_nonneg (by linarith) (by linarith)
  have hKg : 0 ≤ 2 * K / γ₀ ^ 2 := div_nonneg (by linarith) (by positivity)
  have hpow : ‖t‖ * ‖t‖ ^ (1 - 2 * s) = ‖t‖ ^ ((2 : ℝ) - 2 * s) := by
    rw [← Real.rpow_one_add' hr0 (by linarith : (0 : ℝ) < 1 + (1 - 2 * s)).ne']
    congr 1; ring
  have h2 : |Lc t * (u t - b₀)| ≤ 2 * K / γ₀ ^ 2 * ((1 + Λh) / (1 - 2 * s) * K) *
      (R₀ ^ ((2 - 2 * s) - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s)) := by
    rw [abs_mul]
    have hL : |Lc t| ≤ 2 * K / γ₀ ^ 2 * ‖t‖ := by
      rw [← Real.norm_eq_abs]
      exact (Lc.le_opNorm t).trans (mul_le_mul_of_nonneg_right hLc hr0)
    calc _ ≤ (2 * K / γ₀ ^ 2 * ‖t‖) * ((1 + Λh) / (1 - 2 * s) * K * ‖t‖ ^ (1 - 2 * s)) :=
          mul_le_mul hL hub (abs_nonneg _) (mul_nonneg hKg hr0)
      _ = 2 * K / γ₀ ^ 2 * ((1 + Λh) / (1 - 2 * s) * K) * (‖t‖ * ‖t‖ ^ (1 - 2 * s)) := by ring
      _ = 2 * K / γ₀ ^ 2 * ((1 + Λh) / (1 - 2 * s) * K) * ‖t‖ ^ ((2 : ℝ) - 2 * s) := by
          rw [hpow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrb _ (by linarith)) (mul_nonneg hKg (mul_nonneg hCH hK))
  rw [hinner, hcoef]
  have e : μ⁻¹ * (G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * u t) -
      μ⁻¹ * (b₀ * Lc t) = μ⁻¹ * (G₂ t + (((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹ - Lc t) *
        u t + Lc t * (u t - b₀))) := by ring
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hμ)]
  calc _ ≤ μ⁻¹ * (|G₂ t| + (|((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹ - Lc t) * u t| +
        |Lc t * (u t - b₀)|)) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _)))
          (inv_nonneg.2 hμ.le)
    _ ≤ μ⁻¹ * (C₆ * (R₀ ^ ((1 + (β : ℝ)) - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s)) +
        (2 * (K / γ₀ ^ 2 + K * K / γ₀ ^ 3) * K *
          (R₀ ^ ((2 : ℝ) - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s)) +
        2 * K / γ₀ ^ 2 * ((1 + Λh) / (1 - 2 * s) * K) *
          (R₀ ^ ((2 - 2 * s) - (1 + σ' - 2 * s)) * ‖t‖ ^ (1 + σ' - 2 * s)))) :=
        mul_le_mul_of_nonneg_left (add_le_add hG2 (add_le_add h1 h2)) (inv_nonneg.2 hμ.le)
    _ = _ := by ring

end PaperFormalization.Internal

end
