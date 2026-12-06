module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
public import PaperFormalization.Internal.Section4BoundsGeometry

/-! The conditional pointwise estimate for the Section 4 scalar error G₁. -/

set_option autoImplicit false

public section

open scoped ENNReal NNReal ContDiff
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

/-- Conditional pointwise G₁ estimate from the two trace error bounds. -/
theorem section4_g1_pointwise_bound_conditional
    {d : ℕ} {R : ℝ} (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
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
    (G₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hG : G₁ t = γ⁻¹ * (section4BoundsScale h 0 t * tr 0 t +
      section4BoundsScale h 1 t * tr 1 t - 2 * b t)) :
    ENNReal.ofReal |G₁ t| ≤ ENNReal.ofReal (section4BoundsConstant γ M) *
      (ENNReal.ofReal ε * D + ENNReal.ofReal (‖t‖ ^ 2 * |b t|)) := by
  have hC := section4_bounds_constant_facts γ M hγ hM
  have hCpos : 0 < section4BoundsConstant γ M := hC.1
  have hCroot := hC.2.2.2.1
  have hCquad := hC.2.2.2.2
  have hs₀ := section4_bounds_scale_facts σ M hM h hNorm hjet ht (0 : Fin 2)
  have hs₁ := section4_bounds_scale_facts σ M hM h hNorm hjet ht (1 : Fin 2)
  have hscale0nonneg : 0 ≤ section4BoundsScale h 0 t := le_trans (by norm_num) hs₀.1
  have hscale1nonneg : 0 ≤ section4BoundsScale h 1 t := le_trans (by norm_num) hs₁.1
  by_cases hDtop : D = ⊤
  · have hEpsNe : ENNReal.ofReal ε ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hε)
    have hCNe : ENNReal.ofReal (section4BoundsConstant γ M) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr hCpos)
    have hRhsTop : ENNReal.ofReal (section4BoundsConstant γ M) *
        (ENNReal.ofReal ε * D + ENNReal.ofReal (‖t‖ ^ 2 * |b t|)) = ⊤ := by
      calc
        _ = ENNReal.ofReal (section4BoundsConstant γ M) *
            (ENNReal.ofReal ε * ⊤ + ENNReal.ofReal (‖t‖ ^ 2 * |b t|)) := by rw [hDtop]
        _ = ENNReal.ofReal (section4BoundsConstant γ M) * ⊤ := by
          rw [ENNReal.mul_top hEpsNe]
          simp
        _ = ⊤ := ENNReal.mul_top hCNe
    rw [hRhsTop]
    exact le_top
  · have hDof : ENNReal.ofReal D.toReal = D := ENNReal.ofReal_toReal hDtop
    have hDnonneg : 0 ≤ D.toReal := ENNReal.toReal_nonneg
    have htr0R : |tr 0 t - b t| ≤ 2 * ε * D.toReal := by
      have haux := htr0
      rw [← hDof] at haux
      rw [← ENNReal.ofReal_mul (show 0 ≤ 2 * ε by positivity)] at haux
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp haux
    have htr1R : |tr 1 t - b t| ≤ 2 * ε * D.toReal := by
      have haux := htr1
      rw [← hDof] at haux
      rw [← ENNReal.ofReal_mul (show 0 ≤ 2 * ε by positivity)] at haux
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp haux
    let s₀ := section4BoundsScale h 0 t
    let s₁ := section4BoundsScale h 1 t
    let r₀ := Real.sqrt (1 + M 0 ^ 2)
    let r₁ := Real.sqrt (1 + M 1 ^ 2)
    have htri : |s₀ * tr 0 t + s₁ * tr 1 t - 2 * b t| ≤
        s₀ * |tr 0 t - b t| + s₁ * |tr 1 t - b t| +
          ((s₀ - 1) + (s₁ - 1)) * |b t| := by
      have hdecomp : s₀ * tr 0 t + s₁ * tr 1 t - 2 * b t =
          s₀ * (tr 0 t - b t) + s₁ * (tr 1 t - b t) +
            ((s₀ - 1) + (s₁ - 1)) * b t := by ring
      rw [hdecomp]
      calc
        _ ≤ |s₀ * (tr 0 t - b t)| + |s₁ * (tr 1 t - b t)| +
            |((s₀ - 1) + (s₁ - 1)) * b t| := by
          have haux :
              |s₀ * (tr 0 t - b t) + s₁ * (tr 1 t - b t) +
                  ((s₀ - 1) + (s₁ - 1)) * b t| ≤
                |s₀ * (tr 0 t - b t)| + |s₁ * (tr 1 t - b t)| +
                  |((s₀ - 1) + (s₁ - 1)) * b t| := by
            have hab :
                |s₀ * (tr 0 t - b t) + s₁ * (tr 1 t - b t)| ≤
                  |s₀ * (tr 0 t - b t)| + |s₁ * (tr 1 t - b t)| := abs_add_le _ _
            calc
              _ = |(s₀ * (tr 0 t - b t) + s₁ * (tr 1 t - b t)) +
                  ((s₀ - 1) + (s₁ - 1)) * b t| := by congr 1
              _ ≤ |s₀ * (tr 0 t - b t) + s₁ * (tr 1 t - b t)| +
                  |((s₀ - 1) + (s₁ - 1)) * b t| := abs_add_le _ _
              _ ≤ _ := by linarith
          exact haux
        _ = s₀ * |tr 0 t - b t| + s₁ * |tr 1 t - b t| +
            ((s₀ - 1) + (s₁ - 1)) * |b t| := by
          rw [abs_mul, abs_of_nonneg hscale0nonneg, abs_mul,
            abs_of_nonneg hscale1nonneg, abs_mul]
          have hsErr0 : 0 ≤ s₀ - 1 := by dsimp [s₀]; linarith [hs₀.1]
          have hsErr1 : 0 ≤ s₁ - 1 := by dsimp [s₁]; linarith [hs₁.1]
          rw [abs_of_nonneg (add_nonneg hsErr0 hsErr1)]
    have hfirst : γ⁻¹ * (s₀ * |tr 0 t - b t| + s₁ * |tr 1 t - b t|) ≤
        section4BoundsConstant γ M * (ε * D.toReal) := by
      have htrace0 : s₀ * |tr 0 t - b t| ≤ r₀ * (2 * ε * D.toReal) := by
        calc
          _ ≤ s₀ * (2 * ε * D.toReal) :=
            mul_le_mul_of_nonneg_left htr0R hscale0nonneg
          _ ≤ r₀ * (2 * ε * D.toReal) :=
            mul_le_mul_of_nonneg_right hs₀.2.1 (by positivity)
      have htrace1 : s₁ * |tr 1 t - b t| ≤ r₁ * (2 * ε * D.toReal) := by
        calc
          _ ≤ s₁ * (2 * ε * D.toReal) :=
            mul_le_mul_of_nonneg_left htr1R hscale1nonneg
          _ ≤ r₁ * (2 * ε * D.toReal) :=
            mul_le_mul_of_nonneg_right hs₁.2.1 (by positivity)
      calc
        _ ≤ γ⁻¹ * (r₀ * (2 * ε * D.toReal) + r₁ * (2 * ε * D.toReal)) := by
          exact mul_le_mul_of_nonneg_left (add_le_add htrace0 htrace1)
            (inv_nonneg.mpr hγ.le)
        _ = ((2 / γ) * (r₀ + r₁)) * (ε * D.toReal) := by
          dsimp [r₀, r₁]
          field_simp [ne_of_gt hγ]
        _ ≤ section4BoundsConstant γ M * (ε * D.toReal) := by
          exact mul_le_mul_of_nonneg_right (by simpa [r₀, r₁] using hCroot)
            (mul_nonneg hε.le hDnonneg)
    have hsumerr : (s₀ - 1) + (s₁ - 1) ≤
        (M 0 ^ 2 + M 1 ^ 2) * ‖t‖ ^ 2 / 2 := by
      dsimp [s₀, s₁]
      linarith [hs₀.2.2, hs₁.2.2]
    have hsecond : γ⁻¹ * (((s₀ - 1) + (s₁ - 1)) * |b t|) ≤
        section4BoundsConstant γ M * (‖t‖ ^ 2 * |b t|) := by
      calc
        _ ≤ γ⁻¹ * (((M 0 ^ 2 + M 1 ^ 2) / 2) * (‖t‖ ^ 2 * |b t|)) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hγ.le)
          calc
            _ ≤ ((M 0 ^ 2 + M 1 ^ 2) * ‖t‖ ^ 2 / 2) * |b t| :=
              mul_le_mul_of_nonneg_right hsumerr (abs_nonneg _)
            _ = ((M 0 ^ 2 + M 1 ^ 2) / 2) * (‖t‖ ^ 2 * |b t|) := by ring
        _ = ((M 0 ^ 2 + M 1 ^ 2) / (2 * γ)) * (‖t‖ ^ 2 * |b t|) := by
          field_simp [ne_of_gt hγ]
        _ ≤ section4BoundsConstant γ M * (‖t‖ ^ 2 * |b t|) := by
          exact mul_le_mul_of_nonneg_right hCquad
            (mul_nonneg (sq_nonneg ‖t‖) (abs_nonneg _))
    have hGreal : |G₁ t| ≤ section4BoundsConstant γ M *
        (ε * D.toReal + ‖t‖ ^ 2 * |b t|) := by
      rw [hG]
      calc
        _ = γ⁻¹ * |s₀ * tr 0 t + s₁ * tr 1 t - 2 * b t| := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hγ.le)]
        _ ≤ γ⁻¹ * (s₀ * |tr 0 t - b t| + s₁ * |tr 1 t - b t| +
            ((s₀ - 1) + (s₁ - 1)) * |b t|) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hγ.le)
        _ = γ⁻¹ * (s₀ * |tr 0 t - b t| + s₁ * |tr 1 t - b t|) +
            γ⁻¹ * (((s₀ - 1) + (s₁ - 1)) * |b t|) := by ring
        _ ≤ section4BoundsConstant γ M * (ε * D.toReal) +
            section4BoundsConstant γ M * (‖t‖ ^ 2 * |b t|) := add_le_add hfirst hsecond
        _ = _ := by ring
    have hLift : ENNReal.ofReal (section4BoundsConstant γ M *
        (ε * D.toReal + ‖t‖ ^ 2 * |b t|)) =
        ENNReal.ofReal (section4BoundsConstant γ M) *
          (ENNReal.ofReal ε * D + ENNReal.ofReal (‖t‖ ^ 2 * |b t|)) := by
      rw [ENNReal.ofReal_mul (le_of_lt hCpos), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul hε.le, hDof]
    calc
      ENNReal.ofReal |G₁ t| ≤ ENNReal.ofReal (section4BoundsConstant γ M *
          (ε * D.toReal + ‖t‖ ^ 2 * |b t|)) := ENNReal.ofReal_le_ofReal hGreal
      _ = _ := hLift


end PaperFormalization.Internal

end
