module

public import PaperFormalization.Internal.Section3DongBallChart
public import PaperFormalization.Internal.Section3DongBallMatrix
public import PaperFormalization.Internal.Section3DongBallPullback

/-! # Transferring Dong's unit-ball conclusion back to `B(z₀, ρ/2)`

Helper for Dong on balls: the rotation `T = P⁻¹ ∘ split` and the transfer of the gradient
representative, the vertical flux and their bounds through the inverse chart. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)

/-- The isometry `T = P⁻¹ ∘ split` that turns Dong's last coordinate into the laminate
direction `(P ·).snd`. -/
noncomputable def section3DongBallRotation {d : ℕ}
    (P : 𝔼 (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (𝔼 (d + 1 - 1) × ℝ)) : 𝔼 (d + 1) ≃ₗᵢ[ℝ] 𝔼 (d + 1) :=
  (section3DongBallSplit d).trans P.symm

theorem section3DongBallRotation_apply {d : ℕ}
    (P : 𝔼 (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (𝔼 (d + 1 - 1) × ℝ)) (v : 𝔼 (d + 1)) :
    P (section3DongBallRotation P v) = section3DongBallSplit d v :=
  P.apply_symm_apply _

theorem section3DongBallRotation_symm_apply {d : ℕ}
    (P : 𝔼 (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (𝔼 (d + 1 - 1) × ℝ)) (v : 𝔼 (d + 1)) :
    section3DongBallSplit d ((section3DongBallRotation P).symm v) = P v := by
  simp [section3DongBallRotation]

theorem section3DongBallRotation_level {d : ℕ}
    (P : 𝔼 (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (𝔼 (d + 1 - 1) × ℝ)) (z₀ : 𝔼 (d + 1)) (ρ : ℝ)
    (x y : 𝔼 (d + 1)) (hxy : x (Fin.last d) = y (Fin.last d)) :
    (P (section3DongBallChart (section3DongBallRotation P) z₀ ρ x)).snd =
      (P (section3DongBallChart (section3DongBallRotation P) z₀ ρ y)).snd := by
  simp only [section3DongBallChart, map_add, map_smul, section3DongBallRotation_apply,
    WithLp.add_snd, WithLp.smul_snd, section3DongBallSplit_snd, hxy]

/-- A partial Hölder bound on a ball of `𝔼 (d + 1)`, `d ≥ 1`, forces a nonnegative constant
(distinct points on one level exist). -/
theorem section3_dong_ball_holder_const_nonneg {d : ℕ} (hd : 1 ≤ d) (β : NNReal)
    (P : 𝔼 (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (𝔼 (d + 1 - 1) × ℝ)) (z₀ : 𝔼 (d + 1)) {ρ : ℝ} (hρ : 0 < ρ)
    {G : Type*} [NormedAddCommGroup G] (F : 𝔼 (d + 1) → G) (M : ℝ)
    (hF : ∀ x ∈ Metric.ball z₀ ρ, ∀ y ∈ Metric.ball z₀ ρ, (P x).snd = (P y).snd →
      ‖F x - F y‖ ≤ M * dist x y ^ (β : ℝ)) : 0 ≤ M := by
  set T := section3DongBallRotation P
  let e : 𝔼 (d + 1) := EuclideanSpace.single (0 : Fin (d + 1)) (1 / 2 : ℝ)
  have hlast : (Fin.last d) ≠ (0 : Fin (d + 1)) := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have he0 : e (Fin.last d) = (0 : 𝔼 (d + 1)) (Fin.last d) := by
    simp [e, hlast]
  have hne : ‖e‖ = 1 / 2 := by simp [e]
  have hmem (y : 𝔼 (d + 1)) (hy : ‖y‖ < 1) : section3DongBallChart T z₀ ρ y ∈ Metric.ball z₀ ρ := by
    have h := (section3DongBallChart_mem_ball_iff T z₀ hρ 1 y).mpr (mem_ball_zero_iff.mpr hy)
    rwa [mul_one] at h
  have hF' := hF _ (hmem e (by rw [hne]; norm_num)) _ (hmem 0 (by simp))
    (section3DongBallRotation_level P z₀ ρ e 0 he0)
  have hpos : 0 < dist (section3DongBallChart T z₀ ρ e) (section3DongBallChart T z₀ ρ 0) ^ (β : ℝ) := by
    apply Real.rpow_pos_of_pos
    rw [section3DongBallChart_dist T z₀ hρ, dist_zero_right, hne]
    positivity
  by_contra hneg
  have := mul_neg_of_neg_of_pos (not_le.mp hneg) hpos
  linarith [norm_nonneg (F (section3DongBallChart T z₀ ρ e) - F (section3DongBallChart T z₀ ρ 0))]

/-- Dong's unit-ball conclusion for the pulled-back data gives the ball-form conclusion on
`B(z₀, ρ/2)`, with the constant multiplied by `ρ₀⁻²`. -/
theorem section3_dong_ball_transfer {d : ℕ} (β : NNReal) (hβ₁ : β < 1)
    (P : 𝔼 (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (𝔼 (d + 1 - 1) × ℝ)) (z₀ : 𝔼 (d + 1)) {ρ₀ ρ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₀ρ : ρ₀ ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dw Φ G : 𝔼 (d + 1) → 𝔼 (d + 1)) (V : 𝔼 (d + 1) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hGae : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : 𝔼 (d + 1)) (1 / 2))),
      G y = ρ • (section3DongBallRotation P).symm
        (Dw (section3DongBallChart (section3DongBallRotation P) z₀ ρ y)))
    (hVae : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : 𝔼 (d + 1)) (1 / 2))),
      V y = (ρ • (section3DongBallRotation P).symm
        (Φ (section3DongBallChart (section3DongBallRotation P) z₀ ρ y))) (Fin.last d))
    (hGb : ∀ y ∈ Metric.ball (0 : 𝔼 (d + 1)) (1 / 2), ‖G y‖ ≤ M)
    (hHb : ∀ y ∈ Metric.ball (0 : 𝔼 (d + 1)) (1 / 2), ∀ y' ∈ Metric.ball (0 : 𝔼 (d + 1)) (1 / 2),
      ‖(WithLp.toLp 2 (fun i : Fin d => G y i.castSucc) : 𝔼 d) -
        WithLp.toLp 2 (fun i : Fin d => G y' i.castSucc)‖ ≤ M * dist y y' ^ (β : ℝ))
    (hVb : ∀ y ∈ Metric.ball (0 : 𝔼 (d + 1)) (1 / 2), ∀ y' ∈ Metric.ball (0 : 𝔼 (d + 1)) (1 / 2),
      ‖V y - V y'‖ ≤ M * dist y y' ^ (β : ℝ)) :
    ∃ (Gr : 𝔼 (d + 1) → 𝔼 (d + 1)) (V' : 𝔼 (d + 1) → ℝ),
      Gr =ᵐ[volume.restrict (Metric.ball z₀ (ρ / 2))] Dw ∧
      V' =ᵐ[volume.restrict (Metric.ball z₀ (ρ / 2))] (fun x => (P (Φ x)).snd) ∧
      (∀ x ∈ Metric.ball z₀ (ρ / 2), ‖Gr x‖ ≤ ρ₀⁻¹ ^ 2 * M) ∧
      (∀ x ∈ Metric.ball z₀ (ρ / 2), ∀ y ∈ Metric.ball z₀ (ρ / 2),
        ‖(P (Gr x)).fst - (P (Gr y)).fst‖ ≤ ρ₀⁻¹ ^ 2 * M * dist x y ^ (β : ℝ) ∧
        |V' x - V' y| ≤ ρ₀⁻¹ ^ 2 * M * dist x y ^ (β : ℝ)) := by
  set T := section3DongBallRotation P with hT
  have hρ : 0 < ρ := hρ₀.trans_le hρ₀ρ
  set Λ := section3DongBallChart T z₀ ρ with hΛ
  set Λi := section3DongBallChartInv T z₀ ρ with hΛi
  have hballh : Metric.ball z₀ (ρ * (1 / 2)) = Metric.ball z₀ (ρ / 2) := by rw [mul_one_div]
  have h3 : ρ⁻¹ ≤ ρ₀⁻¹ := inv_anti₀ hρ₀ hρ₀ρ
  have hρ₀inv : 1 ≤ ρ₀⁻¹ := (one_le_inv₀ hρ₀).mpr (hρ₀ρ.trans hρ1)
  have hρinv : ρ⁻¹ ≤ ρ₀⁻¹ ^ 2 := h3.trans (by nlinarith)
  have hρinvβ : ρ⁻¹ * ρ⁻¹ ^ (β : ℝ) ≤ ρ₀⁻¹ ^ 2 := by
    have h1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).mpr hρ1
    have h2 : ρ⁻¹ ^ (β : ℝ) ≤ ρ⁻¹ := by
      calc ρ⁻¹ ^ (β : ℝ) ≤ ρ⁻¹ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by exact_mod_cast hβ₁.le)
        _ = ρ⁻¹ := Real.rpow_one _
    calc ρ⁻¹ * ρ⁻¹ ^ (β : ℝ) ≤ ρ₀⁻¹ * ρ₀⁻¹ :=
          mul_le_mul h3 (h2.trans h3) (by positivity) (by positivity)
      _ = ρ₀⁻¹ ^ 2 := by ring
  have hdistΛi (x y : 𝔼 (d + 1)) :
      dist (Λi x) (Λi y) ^ (β : ℝ) = ρ⁻¹ ^ (β : ℝ) * dist x y ^ (β : ℝ) := by
    rw [hΛi, section3DongBallChartInv_dist T z₀ hρ,
      Real.mul_rpow (inv_nonneg.mpr hρ.le) dist_nonneg]
  have hhalf (x : 𝔼 (d + 1)) (hx : x ∈ Metric.ball z₀ (ρ / 2)) :
      Λi x ∈ Metric.ball (0 : 𝔼 (d + 1)) (1 / 2) :=
    section3DongBallChartInv_mem_ball T z₀ hρ (1 / 2) (by rw [hballh]; exact hx)
  have hfstP (v : 𝔼 (d + 1)) :
      (P (ρ⁻¹ • T v)).fst = ρ⁻¹ • WithLp.toLp 2 (fun i : Fin d => v i.castSucc) := by
    rw [LinearIsometryEquiv.map_smul, hT, section3DongBallRotation_apply, WithLp.smul_fst,
      section3DongBallSplit_fst]
  refine ⟨fun x => ρ⁻¹ • T (G (Λi x)), fun x => ρ⁻¹ * V (Λi x), ?_, ?_, ?_, ?_⟩
  · change ∀ᵐ x ∂(volume.restrict (Metric.ball z₀ (ρ / 2))), ρ⁻¹ • T (G (Λi x)) = Dw x
    rw [← hballh, section3DongBallChart_ae_iff T z₀ hρ (1 / 2)]
    filter_upwards [hGae] with y h1
    rw [hΛi, section3DongBallChartInv_chart T z₀ hρ.ne', h1,
      LinearIsometryEquiv.map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul,
      inv_mul_cancel₀ hρ.ne', one_smul]
  · change ∀ᵐ x ∂(volume.restrict (Metric.ball z₀ (ρ / 2))), ρ⁻¹ * V (Λi x) = (P (Φ x)).snd
    rw [← hballh, section3DongBallChart_ae_iff T z₀ hρ (1 / 2)]
    filter_upwards [hVae] with y h1
    rw [hΛi, section3DongBallChartInv_chart T z₀ hρ.ne', h1, PiLp.smul_apply, smul_eq_mul,
      ← section3DongBallSplit_snd, hT, section3DongBallRotation_symm_apply,
      inv_mul_cancel_left₀ hρ.ne']
  · intro x hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ), LinearIsometryEquiv.norm_map]
    exact mul_le_mul hρinv (hGb (Λi x) (hhalf x hx)) (norm_nonneg _) (by positivity)
  · intro x hx y hy
    have hG' := hHb (Λi x) (hhalf x hx) (Λi y) (hhalf y hy)
    have hV' := hVb (Λi x) (hhalf x hx) (Λi y) (hhalf y hy)
    rw [hdistΛi] at hG' hV'
    rw [Real.norm_eq_abs] at hV'
    have hMd : 0 ≤ M * dist x y ^ (β : ℝ) := mul_nonneg hM (Real.rpow_nonneg dist_nonneg _)
    constructor
    · rw [hfstP, hfstP, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
      calc ρ⁻¹ * ‖_ - _‖ ≤ ρ⁻¹ * (M * (ρ⁻¹ ^ (β : ℝ) * dist x y ^ (β : ℝ))) :=
            mul_le_mul_of_nonneg_left hG' (by positivity)
        _ = (ρ⁻¹ * ρ⁻¹ ^ (β : ℝ)) * (M * dist x y ^ (β : ℝ)) := by ring
        _ ≤ ρ₀⁻¹ ^ 2 * (M * dist x y ^ (β : ℝ)) := mul_le_mul_of_nonneg_right hρinvβ hMd
        _ = ρ₀⁻¹ ^ 2 * M * dist x y ^ (β : ℝ) := by ring
    · rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hρ)]
      calc ρ⁻¹ * |_ - _| ≤ ρ⁻¹ * (M * (ρ⁻¹ ^ (β : ℝ) * dist x y ^ (β : ℝ))) :=
            mul_le_mul_of_nonneg_left hV' (by positivity)
        _ = (ρ⁻¹ * ρ⁻¹ ^ (β : ℝ)) * (M * dist x y ^ (β : ℝ)) := by ring
        _ ≤ ρ₀⁻¹ ^ 2 * (M * dist x y ^ (β : ℝ)) := mul_le_mul_of_nonneg_right hρinvβ hMd
        _ = ρ₀⁻¹ ^ 2 * M * dist x y ^ (β : ℝ) := by ring

end PaperFormalization.Internal

end
