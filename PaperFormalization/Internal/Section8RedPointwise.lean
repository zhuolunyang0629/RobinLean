module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import PaperFormalization.Internal.Section4BoundsGeometry

/-! # Section 8 RED: pointwise estimate for the variable scalar error `G₁`

Variable-weight analogue of `section4_g1_pointwise_bound_conditional`: the face weights
`wᵢ = Γᵢ(t)⁻¹` lie in `[0, γ₀⁻¹]`. -/

set_option autoImplicit false

public section

open scoped ENNReal NNReal ContDiff
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

/-- Real form of the variable `G₁` estimate. -/
theorem section8_red_g1_real
    {d : ℕ} {R : ℝ} (γ₀ ε : ℝ) (hγ₀ : 0 < γ₀) (hε : 0 < ε)
    (σ : ℝ≥0) (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (h : Fin 2 → section4C2Graph d R)
    (hNorm : ∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hjet : ∀ i, (h i).val 0 = 0 ∧
      HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Metric.ball 0 R)
    (e₀ e₁ bt Dr : ℝ) (hDr : 0 ≤ Dr)
    (he₀ : |e₀| ≤ 2 * ε * Dr) (he₁ : |e₁| ≤ 2 * ε * Dr)
    (w : Fin 2 → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ γ₀⁻¹) :
    |w 0 * section4BoundsScale h 0 t * e₀ + w 1 * section4BoundsScale h 1 t * e₁ +
      (w 0 * (section4BoundsScale h 0 t - 1) + w 1 * (section4BoundsScale h 1 t - 1)) * bt| ≤
    section4BoundsConstant γ₀ M * (ε * Dr + ‖t‖ ^ 2 * |bt|) := by
  have hC := section4_bounds_constant_facts γ₀ M hγ₀ hM
  have hCroot := hC.2.2.2.1
  have hCquad := hC.2.2.2.2
  have hs₀ := section4_bounds_scale_facts σ M hM h hNorm hjet ht (0 : Fin 2)
  have hs₁ := section4_bounds_scale_facts σ M hM h hNorm hjet ht (1 : Fin 2)
  set s₀ := section4BoundsScale h 0 t with hs₀def
  set s₁ := section4BoundsScale h 1 t with hs₁def
  have hr₀ : 0 ≤ Real.sqrt (1 + M 0 ^ 2) := Real.sqrt_nonneg _
  have hr₁ : 0 ≤ Real.sqrt (1 + M 1 ^ 2) := Real.sqrt_nonneg _
  have hs0nn : 0 ≤ s₀ := by linarith [hs₀.1]
  have hs1nn : 0 ≤ s₁ := by linarith [hs₁.1]
  have hw0 := hw 0
  have hw1 := hw 1
  have hinv : 0 ≤ γ₀⁻¹ := inv_nonneg.mpr hγ₀.le
  have hεD : 0 ≤ ε * Dr := mul_nonneg hε.le hDr
  have habs : |bt| = |bt| := rfl
  have t1 : w 0 * s₀ * |e₀| ≤ γ₀⁻¹ * (Real.sqrt (1 + M 0 ^ 2) * (2 * ε * Dr)) := by
    calc w 0 * s₀ * |e₀| = w 0 * (s₀ * |e₀|) := by ring
      _ ≤ _ := mul_le_mul hw0.2 (mul_le_mul hs₀.2.1 he₀ (abs_nonneg _) hr₀)
          (mul_nonneg hs0nn (abs_nonneg _)) hinv
  have t2 : w 1 * s₁ * |e₁| ≤ γ₀⁻¹ * (Real.sqrt (1 + M 1 ^ 2) * (2 * ε * Dr)) := by
    calc w 1 * s₁ * |e₁| = w 1 * (s₁ * |e₁|) := by ring
      _ ≤ _ := mul_le_mul hw1.2 (mul_le_mul hs₁.2.1 he₁ (abs_nonneg _) hr₁)
          (mul_nonneg hs1nn (abs_nonneg _)) hinv
  have t3 : w 0 * (s₀ - 1) * |bt| ≤ γ₀⁻¹ * ((M 0 ^ 2 * ‖t‖ ^ 2 / 2) * |bt|) := by
    calc w 0 * (s₀ - 1) * |bt| = w 0 * ((s₀ - 1) * |bt|) := by ring
      _ ≤ _ := mul_le_mul hw0.2 (mul_le_mul_of_nonneg_right hs₀.2.2 (abs_nonneg _))
          (mul_nonneg (by linarith [hs₀.1]) (abs_nonneg _)) hinv
  have t4 : w 1 * (s₁ - 1) * |bt| ≤ γ₀⁻¹ * ((M 1 ^ 2 * ‖t‖ ^ 2 / 2) * |bt|) := by
    calc w 1 * (s₁ - 1) * |bt| = w 1 * ((s₁ - 1) * |bt|) := by ring
      _ ≤ _ := mul_le_mul hw1.2 (mul_le_mul_of_nonneg_right hs₁.2.2 (abs_nonneg _))
          (mul_nonneg (by linarith [hs₁.1]) (abs_nonneg _)) hinv
  have habs1 : |w 0 * s₀ * e₀| = w 0 * s₀ * |e₀| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hw0.1 hs0nn)]
  have habs2 : |w 1 * s₁ * e₁| = w 1 * s₁ * |e₁| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hw1.1 hs1nn)]
  have habs3 : |(w 0 * (s₀ - 1) + w 1 * (s₁ - 1)) * bt| =
      w 0 * (s₀ - 1) * |bt| + w 1 * (s₁ - 1) * |bt| := by
    rw [abs_mul, abs_of_nonneg (add_nonneg (mul_nonneg hw0.1 (by linarith [hs₀.1]))
      (mul_nonneg hw1.1 (by linarith [hs₁.1])))]
    ring
  have hroot : γ₀⁻¹ * (Real.sqrt (1 + M 0 ^ 2) * (2 * ε * Dr)) +
      γ₀⁻¹ * (Real.sqrt (1 + M 1 ^ 2) * (2 * ε * Dr)) ≤
      section4BoundsConstant γ₀ M * (ε * Dr) := by
    have : γ₀⁻¹ * (Real.sqrt (1 + M 0 ^ 2) * (2 * ε * Dr)) +
        γ₀⁻¹ * (Real.sqrt (1 + M 1 ^ 2) * (2 * ε * Dr)) =
        ((2 / γ₀) * (Real.sqrt (1 + M 0 ^ 2) + Real.sqrt (1 + M 1 ^ 2))) * (ε * Dr) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right hCroot hεD
  have hquad : γ₀⁻¹ * ((M 0 ^ 2 * ‖t‖ ^ 2 / 2) * |bt|) +
      γ₀⁻¹ * ((M 1 ^ 2 * ‖t‖ ^ 2 / 2) * |bt|) ≤
      section4BoundsConstant γ₀ M * (‖t‖ ^ 2 * |bt|) := by
    have : γ₀⁻¹ * ((M 0 ^ 2 * ‖t‖ ^ 2 / 2) * |bt|) +
        γ₀⁻¹ * ((M 1 ^ 2 * ‖t‖ ^ 2 / 2) * |bt|) =
        ((M 0 ^ 2 + M 1 ^ 2) / (2 * γ₀)) * (‖t‖ ^ 2 * |bt|) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right hCquad (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  calc _ ≤ |w 0 * s₀ * e₀| + |w 1 * s₁ * e₁| +
        |(w 0 * (s₀ - 1) + w 1 * (s₁ - 1)) * bt| := abs_add_three _ _ _
    _ = w 0 * s₀ * |e₀| + w 1 * s₁ * |e₁| +
        (w 0 * (s₀ - 1) * |bt| + w 1 * (s₁ - 1) * |bt|) := by rw [habs1, habs2, habs3]
    _ ≤ section4BoundsConstant γ₀ M * (ε * Dr) + section4BoundsConstant γ₀ M * (‖t‖ ^ 2 * |bt|) := by
        linarith
    _ = _ := by ring

/-- `ENNReal` form of the variable `G₁` estimate, as consumed by RED. -/
theorem section8_red_g1_pointwise
    {d : ℕ} {R : ℝ} (γ₀ ε : ℝ) (hγ₀ : 0 < γ₀) (hε : 0 < ε)
    (σ : ℝ≥0) (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (h : Fin 2 → section4C2Graph d R)
    (hNorm : ∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hjet : ∀ i, (h i).val 0 = 0 ∧
      HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Metric.ball 0 R)
    (tr : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ) (D : ℝ≥0∞)
    (htr0 : ENNReal.ofReal |tr 0 t - b t| ≤ ENNReal.ofReal (2 * ε) * D)
    (htr1 : ENNReal.ofReal |tr 1 t - b t| ≤ ENNReal.ofReal (2 * ε) * D)
    (w : Fin 2 → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ γ₀⁻¹) (G₁ : ℝ)
    (hG : G₁ = w 0 * section4BoundsScale h 0 t * (tr 0 t - b t) +
      w 1 * section4BoundsScale h 1 t * (tr 1 t - b t) +
      (w 0 * (section4BoundsScale h 0 t - 1) + w 1 * (section4BoundsScale h 1 t - 1)) * b t) :
    ENNReal.ofReal |G₁| ≤ ENNReal.ofReal (section4BoundsConstant γ₀ M) *
      (ENNReal.ofReal ε * D + ENNReal.ofReal (‖t‖ ^ 2 * |b t|)) := by
  have hC := section4_bounds_constant_facts γ₀ M hγ₀ hM
  have hCpos : 0 < section4BoundsConstant γ₀ M := hC.1
  by_cases hDtop : D = ⊤
  · have hEpsNe : ENNReal.ofReal ε ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hε)
    have hCNe : ENNReal.ofReal (section4BoundsConstant γ₀ M) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr hCpos)
    have hRhsTop : ENNReal.ofReal (section4BoundsConstant γ₀ M) *
        (ENNReal.ofReal ε * D + ENNReal.ofReal (‖t‖ ^ 2 * |b t|)) = ⊤ := by
      rw [hDtop, ENNReal.mul_top hEpsNe]
      simp [ENNReal.mul_top hCNe]
    rw [hRhsTop]
    exact le_top
  · have hDof : ENNReal.ofReal D.toReal = D := ENNReal.ofReal_toReal hDtop
    have hDnonneg : 0 ≤ D.toReal := ENNReal.toReal_nonneg
    have hbd : ∀ x : ℝ, ENNReal.ofReal |x| ≤ ENNReal.ofReal (2 * ε) * D →
        |x| ≤ 2 * ε * D.toReal := by
      intro x hx
      rw [← hDof, ← ENNReal.ofReal_mul (show 0 ≤ 2 * ε by positivity)] at hx
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hx
    have hGreal := section8_red_g1_real γ₀ ε hγ₀ hε σ M hM h hNorm hjet ht
      (tr 0 t - b t) (tr 1 t - b t) (b t) D.toReal hDnonneg (hbd _ htr0) (hbd _ htr1) w hw
    rw [← hG] at hGreal
    calc ENNReal.ofReal |G₁| ≤ ENNReal.ofReal (section4BoundsConstant γ₀ M *
          (ε * D.toReal + ‖t‖ ^ 2 * |b t|)) := ENNReal.ofReal_le_ofReal hGreal
      _ = _ := by
        rw [ENNReal.ofReal_mul hCpos.le, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul hε.le, hDof]

end PaperFormalization.Internal

end
