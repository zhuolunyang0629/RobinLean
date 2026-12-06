module

public import PaperFormalization.Internal.Section3DongBallChart
public import PaperFormalization.Internal.WeakGradientComp

/-! # Pulling the weak equation and the H¹ pair back to the unit ball

Helper for Dong on balls: a weak identity on `B(z₀, ρ)` tested with smooth compactly supported
functions becomes, after the chart `y ↦ z₀ + ρ • T y` and multiplication by `ρ²`, the identity on
the unit ball; an H¹ pair `(w, Dw)` pulls back to `(w ∘ chart, ρ • T⁻¹ (Dw ∘ chart))`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)

section Pullback

variable {n : ℕ} (T : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) (z₀ : 𝔼 n) {ρ : ℝ}

/-- Pulling a test function back by the inverse chart: the weak identity on `B(z₀, ρ)` becomes the
rescaled identity on the unit ball. -/
theorem section3_dong_ball_rescaled_equation (hρ : 0 < ρ) (X : 𝔼 n → 𝔼 n) (Y : 𝔼 n → ℝ)
    (hXY : ∀ ψ : 𝔼 n → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball z₀ ρ →
      ∫ x in Metric.ball z₀ ρ, (fderiv ℝ ψ x) (X x) = ∫ x in Metric.ball z₀ ρ, Y x * ψ x)
    (φ : 𝔼 n → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) :
    ∫ y in Metric.ball 0 1, (fderiv ℝ φ y) (ρ • T.symm (X (section3DongBallChart T z₀ ρ y))) =
      ∫ y in Metric.ball 0 1, (ρ ^ 2 * Y (section3DongBallChart T z₀ ρ y)) * φ y := by
  set Λ := section3DongBallChart T z₀ ρ with hΛ
  set Λi := section3DongBallChartInv T z₀ ρ with hΛi
  let ψ : 𝔼 n → ℝ := fun x => φ (Λi x)
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ :=
    hφ.comp (section3DongBallChartInv_contDiff T z₀)
  have hψc : HasCompactSupport ψ :=
    hφc.comp_homeomorph (section3DongBallHomeomorph T z₀ hρ.ne').symm
  have hψs : tsupport ψ ⊆ Metric.ball z₀ ρ := by
    intro x hx
    have hx' : Λi x ∈ tsupport φ :=
      (tsupport_comp_subset_preimage φ (section3DongBallHomeomorph T z₀ hρ.ne').symm.continuous) hx
    have h1 := hφs hx'
    rw [← section3DongBallChart_mem_ball_iff T z₀ hρ, mul_one,
      section3DongBallChart_chartInv T z₀ hρ.ne'] at h1
    exact h1
  have hderiv (y v : 𝔼 n) : (fderiv ℝ ψ (Λ y)) v = (fderiv ℝ φ y) (ρ⁻¹ • T.symm v) := by
    have hd : HasFDerivAt ψ ((fderiv ℝ φ (Λi (Λ y))).comp
        (ρ⁻¹ • (T.symm.toContinuousLinearEquiv : 𝔼 n →L[ℝ] 𝔼 n))) (Λ y) :=
      ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp (Λ y)
        (section3DongBallChartInv_hasFDerivAt T z₀ (Λ y))
    rw [hd.fderiv, hΛi, hΛ, section3DongBallChartInv_chart T z₀ hρ.ne']
    rfl
  have hcv (G : 𝔼 n → ℝ) :
      ∫ x in Metric.ball z₀ ρ, G x = ρ ^ n * ∫ y in Metric.ball 0 1, G (Λ y) := by
    rw [section3DongBallChart_setIntegral T z₀ hρ 1 G, mul_one, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n hρ.ne'), one_mul]
  have h := hXY ψ hψ hψc hψs
  rw [hcv, hcv] at h
  have h' := mul_left_cancel₀ (pow_ne_zero n hρ.ne') h
  have hψΛ (y : 𝔼 n) : ψ (Λ y) = φ y := by
    simp only [ψ, hΛi, hΛ, section3DongBallChartInv_chart T z₀ hρ.ne']
  calc ∫ y in Metric.ball 0 1, (fderiv ℝ φ y) (ρ • T.symm (X (Λ y)))
      = ∫ y in Metric.ball 0 1, ρ ^ 2 * (fderiv ℝ ψ (Λ y)) (X (Λ y)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [hderiv, map_smul, smul_eq_mul]
        field_simp
    _ = ρ ^ 2 * ∫ y in Metric.ball 0 1, Y (Λ y) * ψ (Λ y) := by
        rw [integral_const_mul, h']
    _ = ∫ y in Metric.ball 0 1, (ρ ^ 2 * Y (Λ y)) * φ y := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [hψΛ]
        ring


/-- Pullback of an H¹ pair on `B(z₀, ρ)` to the unit ball by the chart: the rescaled gradient is
`ρ • T⁻¹ (Dw ∘ chart)`. -/
theorem section3_dong_ball_pullback_h1 (hρ : 0 < ρ)
    (U : TopologicalSpace.Opens (𝔼 n)) (hU : (U : Set (𝔼 n)) = Metric.ball z₀ ρ)
    (w : 𝔼 n → ℝ) (Dw : 𝔼 n → 𝔼 n)
    (hw : MemLp w 2 (volume.restrict (Metric.ball z₀ ρ)))
    (hDw : MemLp Dw 2 (volume.restrict (Metric.ball z₀ ρ)))
    (hwg : Sobolev.has_weak_gradient_on U w Dw) :
    MemLp (fun y => w (section3DongBallChart T z₀ ρ y)) 2 (volume.restrict (Metric.ball 0 1)) ∧
    MemLp (fun y => ρ • T.symm (Dw (section3DongBallChart T z₀ ρ y))) 2
      (volume.restrict (Metric.ball 0 1)) ∧
    Sobolev.has_weak_gradient_on ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
      (fun y => w (section3DongBallChart T z₀ ρ y))
      (fun y => ρ • T.symm (Dw (section3DongBallChart T z₀ ρ y))) := by
  let Y : TopologicalSpace.Opens (𝔼 n) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hball : Metric.ball z₀ ρ = Metric.ball z₀ (ρ * 1) := by rw [mul_one]
  have hXY : Set.MapsTo (section3DongBallChart T z₀ ρ) (Y : Set (𝔼 n)) U := by
    intro y hy
    rw [hU, hball, section3DongBallChart_mem_ball_iff T z₀ hρ]
    exact hy
  have hXinvW : Set.MapsTo (section3DongBallChartInv T z₀ ρ) U (Y : Set (𝔼 n)) := by
    intro x hx
    rw [hU, hball] at hx
    exact section3DongBallChartInv_mem_ball T z₀ hρ 1 hx
  have hXL : ∀ y ∈ (Y : Set (𝔼 n)),
      ‖fderiv ℝ (section3DongBallChart T z₀ ρ) y‖ ≤ ρ + ρ⁻¹ := by
    intro y _
    rw [section3DongBallChart_fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    have h1 : ‖(T.toContinuousLinearEquiv : 𝔼 n →L[ℝ] 𝔼 n)‖ ≤ 1 :=
      T.toLinearIsometry.norm_toContinuousLinearMap_le
    nlinarith [inv_pos.mpr hρ, norm_nonneg (T.toContinuousLinearEquiv : 𝔼 n →L[ℝ] 𝔼 n)]
  have hXinvL : ∀ x ∈ (U : Set (𝔼 n)),
      ‖fderiv ℝ (section3DongBallChartInv T z₀ ρ) x‖ ≤ ρ + ρ⁻¹ := by
    intro x _
    rw [section3DongBallChartInv_fderiv, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hρ)]
    have h1 : ‖(T.symm.toContinuousLinearEquiv : 𝔼 n →L[ℝ] 𝔼 n)‖ ≤ 1 :=
      T.symm.toLinearIsometry.norm_toContinuousLinearMap_le
    nlinarith [inv_pos.mpr hρ, norm_nonneg (T.symm.toContinuousLinearEquiv : 𝔼 n →L[ℝ] 𝔼 n)]
  have hU' : volume.restrict (U : Set (𝔼 n)) = volume.restrict (Metric.ball z₀ ρ) := by rw [hU]
  have h := has_weak_gradient_on_comp_diffeo U Y (section3DongBallChart T z₀ ρ)
    (section3DongBallChartInv T z₀ ρ) hXY hXinvW
    (fun y _ => section3DongBallChartInv_chart T z₀ hρ.ne' y)
    (fun x _ => section3DongBallChart_chartInv T z₀ hρ.ne' x)
    (section3DongBallChart_contDiff T z₀).contDiffOn
    (section3DongBallChartInv_contDiff T z₀).contDiffOn (ρ + ρ⁻¹) hXL hXinvL w Dw
    (by rw [hU']; exact hw) (by rw [hU']; exact hDw) hwg
  have hadj : (fun y => (ContinuousLinearMap.adjoint
      (fderiv ℝ (section3DongBallChart T z₀ ρ) y)) (Dw (section3DongBallChart T z₀ ρ y))) =
      fun y => ρ • T.symm (Dw (section3DongBallChart T z₀ ρ y)) := by
    funext y
    rw [section3DongBallChart_fderiv, map_smulₛₗ, LinearIsometryEquiv.adjoint_eq_symm]
    simp
  rw [hadj] at h
  exact h

theorem section3_dong_ball_eLpNorm_pullback_le {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀ρ : ρ₀ ≤ ρ)
    (hρ1 : ρ ≤ 1) (w : 𝔼 n → ℝ) (hw : MemLp w 2 (volume.restrict (Metric.ball z₀ ρ))) :
    eLpNorm (fun y => w (section3DongBallChart T z₀ ρ y)) 2 (volume.restrict (Metric.ball 0 1)) ≤
      ENNReal.ofReal (ρ₀⁻¹ ^ n * (eLpNorm w 2 (volume.restrict (Metric.ball z₀ ρ))).toReal) := by
  have hρ : 0 < ρ := hρ₀.trans_le hρ₀ρ
  have hball1 : Metric.ball z₀ (ρ * 1) = Metric.ball z₀ ρ := by rw [mul_one]
  rw [section3DongBallChart_eLpNorm T z₀ hρ 1 (by rw [hball1]; exact hw.aestronglyMeasurable)
      (p := 2) (by norm_num), hball1, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hw.eLpNorm_ne_top, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have ha1 : 1 ≤ (ρ ^ n)⁻¹ := (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hρ.le hρ1)
  have ha2 : (ρ ^ n)⁻¹ ≤ ρ₀⁻¹ ^ n := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hρ.le) (inv_anti₀ hρ₀ hρ₀ρ) _
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc ((ρ ^ n)⁻¹) ^ ((1 / (2 : ℝ≥0∞)).toReal) ≤ ((ρ ^ n)⁻¹) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ha1 (by rw [ENNReal.toReal_div]; norm_num)
    _ = (ρ ^ n)⁻¹ := Real.rpow_one _
    _ ≤ ρ₀⁻¹ ^ n := ha2


end Pullback

end PaperFormalization.Internal

end
