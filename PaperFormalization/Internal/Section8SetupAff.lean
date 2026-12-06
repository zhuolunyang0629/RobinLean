module

public import PaperFormalization.Internal.Section8SetupAffAux
public import PaperFormalization.Internal.Section8SetupCoeff
public import PaperFormalization.Internal.Section5MainAffMain
public import PaperFormalization.Internal.Section5MainAffMVT
public import PaperFormalization.Internal.Section5MainAffLip
public import PaperFormalization.Internal.Section5MainAffHolder

/-! # Section 8 thin-regime setup: bounds for the Γ-weighted coefficients and datum

`section8_affine_datum_bounds : A52.s8_affine_datum_bounds_statement` (pattern `section5_affine_datum_lipschitz`).
Constants: `c_T = |2μ − 2γ̄⁻¹|⁻¹` off resonance (`0` at resonance), `c_B = c_T(2γ₀⁻¹ + 2γ₀⁻²|Λ|)`,
`C₁ = 1 + c_B + γ₀⁻¹M + |Λ|(c_B M + c_B M² + γ₀⁻¹M) + |Λ|(c_B M + γ₀⁻¹)` (`M = M₀ + M₁`),
`T = 1 + R₀ + (2R₀)^{1−θ}`, `C = C₁T + c_B + γ₀⁻¹ + 1`. `gNew(0) = 0` is the coefficient cancellation; the Lipschitz bound is
`section8_aff_gnew_lip` with the variable factor `Γᵢ` (`|Γᵢ| ≤ |Λ|`, `|Λ|`-Lipschitz on the ball by the mean
value inequality); the Hölder bound is `section5_aff_holder_norm_le`. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal ContDiff

open PaperFormalization PaperFormalization.Section3 PaperFormalization.Section4 PaperFormalization.Section5
open PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

theorem section8_affine_datum_bounds : s8_affine_datum_bounds_statement := by
  intro d R₀ μ γ₀ Λ γbar σ θ M hμ hγ₀ hR₀ hθ hM
  obtain ⟨cT, hcT_def⟩ : ∃ x : ℝ, x = (if μ * γbar = 1 then 0 else |2 * μ - 2 * γbar⁻¹|⁻¹) := ⟨_, rfl⟩
  have hcT : 0 ≤ cT := by
    rw [hcT_def]; split_ifs
    · exact le_rfl
    · exact inv_nonneg.2 (abs_nonneg _)
  have hg1 : 0 ≤ γ₀⁻¹ := inv_nonneg.2 hγ₀.le
  have hΛa : 0 ≤ |Λ| := abs_nonneg _
  have hMx : 0 ≤ M 0 + M 1 := add_nonneg (hM 0) (hM 1)
  have hMi : ∀ i, M i ≤ M 0 + M 1 := by
    intro i; fin_cases i
    · exact le_add_of_nonneg_right (hM 1)
    · exact le_add_of_nonneg_left (hM 0)
  obtain ⟨cB, hcB_def⟩ : ∃ x : ℝ, x = cT * (2 * γ₀⁻¹ + 2 * γ₀⁻¹ * γ₀⁻¹ * |Λ|) := ⟨_, rfl⟩
  have hcB : 0 ≤ cB := by rw [hcB_def]; positivity
  obtain ⟨C₁, hC₁_def⟩ : ∃ x : ℝ, x = 1 + cB + γ₀⁻¹ * (M 0 + M 1) +
      |Λ| * (cB * (M 0 + M 1) + cB * (M 0 + M 1) * (M 0 + M 1) + γ₀⁻¹ * (M 0 + M 1)) +
      |Λ| * (cB * (M 0 + M 1) + γ₀⁻¹) := ⟨_, rfl⟩
  have hC₁ : 1 ≤ C₁ := by
    have : 0 ≤ cB + γ₀⁻¹ * (M 0 + M 1) +
        |Λ| * (cB * (M 0 + M 1) + cB * (M 0 + M 1) * (M 0 + M 1) + γ₀⁻¹ * (M 0 + M 1)) +
        |Λ| * (cB * (M 0 + M 1) + γ₀⁻¹) := by positivity
    rw [hC₁_def]; linarith only [this]
  obtain ⟨T, hT_def⟩ : ∃ x : ℝ, x = 1 + R₀ + (2 * R₀) ^ (1 - (θ : ℝ)) := ⟨_, rfl⟩
  have hTpow : 0 ≤ (2 * R₀) ^ (1 - (θ : ℝ)) := Real.rpow_nonneg (by linarith only [hR₀]) _
  have hT1 : 1 ≤ T := by rw [hT_def]; linarith only [hR₀, hTpow]
  have hC₁T : C₁ ≤ C₁ * T := le_mul_of_one_le_right (by linarith) hT1
  refine ⟨C₁ * T + cB + γ₀⁻¹ + 1, by linarith, ?_⟩
  intro ε L hε hL h Γ g hΓ hγbar hg hh0 hnorm hgb hgL c gNew
  have hP0 : 0 ≤ L + 1 := by linarith
  have hball0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀ :=
    Metric.mem_ball_self hR₀
  have hΓ0 : ∀ i, γ₀ ≤ Γ i 0 := fun i => ((hΓ i).1 0 hball0).1
  have hg0 : ∀ i, |g i 0| ≤ 1 := fun i => hgb i 0 hball0
  have hgrad : ∀ i, ‖gradient (g i) 0‖ ≤ L := by
    intro i
    have hlip : LipschitzOnWith L.toNNReal (g i) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀) := by
      refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_
      rw [Real.dist_eq, Real.coe_toNNReal _ hL, dist_eq_norm]
      exact hgL i t ht t' ht'
    have h1 := norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds hball0) hlip
    rw [Real.coe_toNNReal _ hL] at h1
    have e : gradient (g i) 0 = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ (g i) 0) := rfl
    rw [e, LinearIsometryEquiv.norm_map]
    exact h1
  have hΓgrad : ∀ i, ‖gradient (Γ i) 0‖ ≤ |Λ| := by
    intro i
    have e : gradient (Γ i) 0 = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ (Γ i) 0) := rfl
    rw [e, LinearIsometryEquiv.norm_map]
    exact ((hΓ i).2.2.1 0 hball0).trans (le_abs_self _)
  have hcb := section8_aff_coeff_bounds ε μ γbar γ₀ Λ L 1 Γ g hε hγ₀ hΓ0 hg0 hgrad hΓgrad
  simp only [one_mul] at hcb
  rw [← hcT_def] at hcb
  have hA : |c.1| ≤ 1 := hcb.1
  have hbN : |c.2.2| ≤ γ₀⁻¹ := hcb.2.1
  have hbT : ‖c.2.1‖ ≤ cB * (L + 1) := by
    refine hcb.2.2.trans ?_
    rw [hcB_def, mul_assoc cT]
    refine mul_le_mul_of_nonneg_left ?_ hcT
    have e : (2 * γ₀⁻¹ + 2 * γ₀⁻¹ * γ₀⁻¹ * |Λ|) * (L + 1) =
        2 * γ₀⁻¹ * L + γ₀⁻¹ * (2 * γ₀⁻¹ * |Λ|) + (2 * γ₀⁻¹ + 2 * γ₀⁻¹ * γ₀⁻¹ * |Λ| * L) := by ring
    have p : 0 ≤ 2 * γ₀⁻¹ + 2 * γ₀⁻¹ * γ₀⁻¹ * |Λ| * L := by positivity
    rw [e]
    linarith
  -- `gNew(0) = 0` (coefficient cancellation)
  have hγbar0 : 0 < γbar := by
    rw [hγbar]
    exact div_pos two_pos (add_pos (inv_pos.2 (hγ₀.trans_le (hΓ0 0))) (inv_pos.2 (hγ₀.trans_le (hΓ0 1))))
  have hgN0 : ∀ i, gNew i 0 = 0 :=
    (section8_affine_coefficients d ε μ γbar Γ g (fun i => (h i).val) hε hγbar0 (hγ₀.trans_le (hΓ0 0))
      (hγ₀.trans_le (hΓ0 1)) hh0).1
  -- graph bounds
  have hM12 : ∀ i, (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀, ‖fderiv ℝ (h i).val t‖ ≤ M i) ∧
      (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀, ‖fderiv ℝ (fderiv ℝ (h i).val) t‖ ≤ M i) :=
    fun i => section5_aff_norm_parts σ (h i) (M i) (hM i) (hnorm i)
  have hmvt := fun i => section5_aff_mvt R₀ (M i) (h i).val (h i).property (hM12 i).1 (hM12 i).2
  -- Γ bounds on the ball
  have hΓabs : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀, |Γ i t| ≤ |Λ| := by
    intro i t ht
    have h1 := (hΓ i).1 t ht
    rw [abs_of_pos (hγ₀.trans_le h1.1)]
    exact h1.2.trans (le_abs_self _)
  have hΓL : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀, |Γ i t - Γ i t'| ≤ |Λ| * ‖t - t'‖ :=
    fun i => section8_lip_of_fderiv_le (hΓ i).2.1 fun t ht => ((hΓ i).2.2.1 t ht).trans (le_abs_self _)
  have hlip : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
      |gNew i t - gNew i t'| ≤ (C₁ * (L + 1)) * ‖t - t'‖ := by
    intro i t ht t' ht'
    let ν : EuclideanSpace ℝ (Fin d) → ℝ := fun s =>
      if i = 0 then -inner ℝ c.2.1 (gradient (h i).val s) + c.2.2
      else inner ℝ c.2.1 (gradient (h i).val s) - c.2.2
    have h1 : ∀ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
        ∀ s' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
        |fderiv ℝ (h i).val s c.2.1 - fderiv ℝ (h i).val s' c.2.1| ≤ (‖c.2.1‖ * M i) * ‖s - s'‖ := by
      intro s hs s' hs'
      rw [← ContinuousLinearMap.sub_apply, ← Real.norm_eq_abs]
      calc ‖(fderiv ℝ (h i).val s - fderiv ℝ (h i).val s') c.2.1‖
          ≤ ‖fderiv ℝ (h i).val s - fderiv ℝ (h i).val s'‖ * ‖c.2.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M i * ‖s - s'‖) * ‖c.2.1‖ :=
            mul_le_mul_of_nonneg_right ((hmvt i).2 s hs s' hs') (norm_nonneg _)
        _ = _ := by ring
    have hν : ∀ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
        ∀ s' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
        |ν s - ν s'| ≤ (‖c.2.1‖ * M i) * ‖s - s'‖ := by
      intro s hs s' hs'
      by_cases hi : i = 0
      · simp only [ν, if_pos hi, section5_aff_inner_gradient]
        rw [show -fderiv ℝ (h i).val s c.2.1 + c.2.2 - (-fderiv ℝ (h i).val s' c.2.1 + c.2.2) =
          -(fderiv ℝ (h i).val s c.2.1 - fderiv ℝ (h i).val s' c.2.1) by ring, abs_neg]
        exact h1 s hs s' hs'
      · simp only [ν, if_neg hi, section5_aff_inner_gradient]
        rw [show fderiv ℝ (h i).val s c.2.1 - c.2.2 - (fderiv ℝ (h i).val s' c.2.1 - c.2.2) =
          (fderiv ℝ (h i).val s c.2.1 - fderiv ℝ (h i).val s' c.2.1) by ring]
        exact h1 s hs s' hs'
    have hν' : ∀ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
        |ν s| ≤ ‖c.2.1‖ * M i + |c.2.2| := by
      intro s hs
      have h2 : |fderiv ℝ (h i).val s c.2.1| ≤ ‖c.2.1‖ * M i := by
        rw [← Real.norm_eq_abs]
        calc ‖fderiv ℝ (h i).val s c.2.1‖ ≤ ‖fderiv ℝ (h i).val s‖ * ‖c.2.1‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ M i * ‖c.2.1‖ := mul_le_mul_of_nonneg_right ((hM12 i).1 s hs) (norm_nonneg _)
          _ = _ := by ring
      by_cases hi : i = 0
      · simp only [ν, if_pos hi, section5_aff_inner_gradient]
        calc |-fderiv ℝ (h i).val s c.2.1 + c.2.2| ≤ |-fderiv ℝ (h i).val s c.2.1| + |c.2.2| :=
              abs_add_le _ _
          _ ≤ _ := by rw [abs_neg]; linarith only [h2]
      · simp only [ν, if_neg hi, section5_aff_inner_gradient]
        calc |fderiv ℝ (h i).val s c.2.1 - c.2.2| ≤ |fderiv ℝ (h i).val s c.2.1| + |c.2.2| :=
              abs_sub _ _
          _ ≤ _ := by linarith only [h2]
    have hDh : ∀ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
        ∀ s' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
        |‖fderiv ℝ (h i).val s‖ - ‖fderiv ℝ (h i).val s'‖| ≤ M i * ‖s - s'‖ :=
      fun s hs s' hs' => (abs_norm_sub_norm_le _ _).trans ((hmvt i).2 s hs s' hs')
    have key := section8_aff_gnew_lip (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀) (g i) (h i).val ν
      (Γ i) (fun s => ‖fderiv ℝ (h i).val s‖) c.1 c.2.2 (if i = 0 then ε / 2 else -ε / 2) L (M i)
      (‖c.2.1‖ * M i) (‖c.2.1‖ * M i + |c.2.2|) |Λ| c.2.1 hΛa
      (by have := norm_nonneg c.2.1; have := hM i; positivity) (hgL i) (hmvt i).1 hDh hν hν'
      (hΓabs i) (hΓL i) t ht t' ht'
    have hconst := section8_aff_const_le hL hcB hg1 (hM i) (hMi i) hΛa (norm_nonneg _) hbT (abs_nonneg _) hbN
    rw [← hC₁_def] at hconst
    exact key.trans (mul_le_mul_of_nonneg_right hconst (norm_nonneg _))
  have hCC : C₁ ≤ C₁ * T + cB + γ₀⁻¹ + 1 := by linarith
  refine ⟨hA, hbT.trans (mul_le_mul_of_nonneg_right (by linarith) hP0), hbN.trans (by linarith), ?_, ?_⟩
  · intro i t ht t' ht'
    refine (hlip i t ht t' ht').trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hP0) (norm_nonneg _)
  · intro i
    have h1 := section5_aff_holder_norm_le R₀ (C₁ * (L + 1)) θ hR₀ (by positivity) hθ (gNew i)
      (hgN0 i) (hlip i)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : R₀ + (2 * R₀) ^ (1 - (θ : ℝ)) ≤ T := by rw [hT_def]; linarith only
    have hKL : 0 ≤ C₁ * (L + 1) := by positivity
    calc C₁ * (L + 1) * (R₀ + (2 * R₀) ^ (1 - (θ : ℝ))) ≤ C₁ * (L + 1) * T :=
          mul_le_mul_of_nonneg_left hle hKL
      _ = C₁ * T * (L + 1) := by ring
      _ ≤ (C₁ * T + cB + γ₀⁻¹ + 1) * (L + 1) := mul_le_mul_of_nonneg_right (by linarith) hP0

end PaperFormalization.Internal

end
