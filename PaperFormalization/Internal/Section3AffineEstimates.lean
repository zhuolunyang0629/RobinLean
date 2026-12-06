module

public import PaperFormalization.Internal.Section3AffineGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
public section
open scoped NNReal ENNReal BigOperators

namespace PaperFormalization.Internal

theorem section3_affine_estimates :
    ∀ (n : ℕ) (γ₀ R c₁ c₂ : ℝ),
      0 < γ₀ → 0 < R → 0 < c₁ → 0 < c₂ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (ε γ : ℝ)
          (h g : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
          (ξ : EuclideanSpace ℝ (Fin n)),
          0 < ε → γ₀ ≤ γ →
          PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ h →
          ξ ∈ Metric.ball 0 R → g 1 ξ = -g 0 ξ →
          let p := ε / 2 + h 0 ξ + γ / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2)
          let q := -ε / 2 + h 1 ξ - γ / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2)
          let A := (g 0 ξ - g 1 ξ) / (p - q)
          let B := (p * g 1 ξ - q * g 0 ξ) / (p - q)
          |A| ≤ C * |g 0 ξ| ∧ |B| ≤ C * ‖ξ‖ ^ 2 * |g 0 ξ| := by
  intro n γ₀ R c₁ c₂ hγ₀ hR hc₁ hc₂
  let C : ℝ := Real.sqrt (1 + c₂ ^ 2) *
    (1 / γ₀ + c₂ / γ₀ + c₂ ^ 2 + 1)
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro ε γ h g ξ hε hγ hgeom hξ hanti
    dsimp only
    let p : ℝ := ε / 2 + h 0 ξ + γ / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2)
    let q : ℝ := -ε / 2 + h 1 ξ - γ / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2)
    let A : ℝ := (g 0 ξ - g 1 ξ) / (p - q)
    let B : ℝ := (p * g 1 ξ - q * g 0 ξ) / (p - q)
    let M : ℝ := Real.sqrt (1 + c₂ ^ 2)
    let v₀ : ℝ := 1 / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2)
    let v₁ : ℝ := 1 / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2)
    have hγpos : 0 < γ := lt_of_lt_of_le hγ₀ hγ
    have hMpos : 0 < M := by dsimp [M]; positivity
    have hMnonneg : 0 ≤ M := le_of_lt hMpos
    have hDsup₀ := section3_graph_deriv_norm_le hgeom hc₂ (0 : Fin 2) hξ
    have hDsup₁ := section3_graph_deriv_norm_le hgeom hc₂ (1 : Fin 2) hξ
    have hDcenter₀ := section3_graph_deriv_at_le hgeom hc₂ (0 : Fin 2) hξ
    have hDcenter₁ := section3_graph_deriv_at_le hgeom hc₂ (1 : Fin 2) hξ
    have hDsqSup₀ : ‖fderiv ℝ (h 0) ξ‖ ^ 2 ≤ c₂ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hDsup₀)
        (add_nonneg (norm_nonneg (fderiv ℝ (h 0) ξ)) hc₂.le)]
    have hDsqSup₁ : ‖fderiv ℝ (h 1) ξ‖ ^ 2 ≤ c₂ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hDsup₁)
        (add_nonneg (norm_nonneg (fderiv ℝ (h 1) ξ)) hc₂.le)]
    have hroot₀ : Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2) ≤ M := by
      dsimp [M]
      apply Real.sqrt_le_sqrt
      linarith [hDsqSup₀]
    have hroot₁ : Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2) ≤ M := by
      dsimp [M]
      apply Real.sqrt_le_sqrt
      linarith [hDsqSup₁]
    have hfrac₀ : γ / M ≤ γ / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2) := by
      calc
        γ / M = γ * (1 / M) := by ring
        _ ≤ γ * (1 / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (by positivity) hroot₀) hγpos.le
        _ = γ / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2) := by ring
    have hfrac₁ : γ / M ≤ γ / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2) := by
      calc
        γ / M = γ * (1 / M) := by ring
        _ ≤ γ * (1 / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (by positivity) hroot₁) hγpos.le
        _ = γ / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2) := by ring
    have hsep : 0 ≤ h 0 ξ - h 1 ξ := by
      have hgeomSep := hgeom.2.1 ξ hξ
      have hquad : 0 ≤ c₁ * ‖ξ‖ ^ 2 := mul_nonneg hc₁.le (sq_nonneg _)
      linarith
    have hpminusq : p - q = ε + (h 0 ξ - h 1 ξ) +
        γ / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2) +
        γ / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2) := by
      dsimp [p, q]
      ring
    have hlow : 2 * γ / M ≤ p - q := by
      calc
        2 * γ / M = γ / M + γ / M := by ring
        _ ≤ γ / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2) +
            γ / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2) := add_le_add hfrac₀ hfrac₁
        _ ≤ ε + (h 0 ξ - h 1 ξ) +
            γ / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2) +
            γ / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2) := by
          have hbase : 0 ≤ ε + (h 0 ξ - h 1 ξ) := add_nonneg hε.le hsep
          linarith
        _ = p - q := hpminusq.symm
    have hpq : 0 < p - q := by
      have : 0 < 2 * γ / M := by positivity
      exact lt_of_lt_of_le this hlow
    have hinv : 1 / (p - q) ≤ M / (2 * γ) := by
      calc
        1 / (p - q) ≤ 1 / (2 * γ / M) :=
          one_div_le_one_div_of_le (by positivity) hlow
        _ = M / (2 * γ) := by field_simp [ne_of_gt hγpos]
    have hAcoef : 2 / (p - q) ≤ M / γ := by
      calc
        2 / (p - q) = 2 * (1 / (p - q)) := by ring
        _ ≤ 2 * (M / (2 * γ)) :=
          mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ = M / γ := by field_simp [ne_of_gt hγpos]
    have hAcoef₀ : M / γ ≤ M / γ₀ := by
      have hrecip : 1 / γ ≤ 1 / γ₀ := one_div_le_one_div_of_le hγ₀ hγ
      calc
        M / γ = M * (1 / γ) := by ring
        _ ≤ M * (1 / γ₀) := mul_le_mul_of_nonneg_left hrecip hMnonneg
        _ = M / γ₀ := by ring
    have hAeq : |A| = (2 / (p - q)) * |g 0 ξ| := by
      dsimp [A]
      rw [hanti, abs_div, abs_of_pos hpq]
      rw [show g 0 ξ - -g 0 ξ = g 0 ξ * 2 by ring]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hA : |A| ≤ C * |g 0 ξ| := by
      rw [hAeq]
      have hcoeff : M / γ₀ ≤ C := by
        dsimp [C, M]
        have hle : γ₀⁻¹ ≤ 1 / γ₀ + c₂ / γ₀ + c₂ ^ 2 + 1 := by
          have hnonneg : 0 ≤ c₂ / γ₀ + c₂ ^ 2 + 1 := by positivity
          have hle' : 1 / γ₀ ≤ 1 / γ₀ + (c₂ / γ₀ + c₂ ^ 2 + 1) :=
            le_add_of_nonneg_right hnonneg
          calc
            γ₀⁻¹ ≤ 1 / γ₀ := by simp [one_div]
            _ ≤ 1 / γ₀ + (c₂ / γ₀ + c₂ ^ 2 + 1) := hle'
            _ = 1 / γ₀ + c₂ / γ₀ + c₂ ^ 2 + 1 := by ring
        exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
      calc
        (2 / (p - q)) * |g 0 ξ| ≤ (M / γ) * |g 0 ξ| :=
          mul_le_mul_of_nonneg_right hAcoef (abs_nonneg _)
        _ ≤ (M / γ₀) * |g 0 ξ| :=
          mul_le_mul_of_nonneg_right hAcoef₀ (abs_nonneg _)
        _ ≤ C * |g 0 ξ| := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
    have hdsq₀ : ‖fderiv ℝ (h 0) ξ‖ ^ 2 ≤ c₂ ^ 2 * ‖ξ‖ ^ 2 := by
      have hnonneg : 0 ≤ c₂ * ‖ξ‖ := mul_nonneg hc₂.le (norm_nonneg ξ)
      nlinarith [mul_nonneg (sub_nonneg.mpr hDcenter₀) (add_nonneg (norm_nonneg (fderiv ℝ (h 0) ξ)) hnonneg)]
    have hdsq₁ : ‖fderiv ℝ (h 1) ξ‖ ^ 2 ≤ c₂ ^ 2 * ‖ξ‖ ^ 2 := by
      have hnonneg : 0 ≤ c₂ * ‖ξ‖ := mul_nonneg hc₂.le (norm_nonneg ξ)
      nlinarith [mul_nonneg (sub_nonneg.mpr hDcenter₁) (add_nonneg (norm_nonneg (fderiv ℝ (h 1) ξ)) hnonneg)]
    have hv₀ := section3_reciprocal_sqrt_error ‖fderiv ℝ (h 0) ξ‖ (norm_nonneg (fderiv ℝ (h 0) ξ))
    have hv₁ := section3_reciprocal_sqrt_error ‖fderiv ℝ (h 1) ξ‖ (norm_nonneg (fderiv ℝ (h 1) ξ))
    have hv₀' : 0 ≤ 1 - v₀ ∧ 1 - v₀ ≤ c₂ ^ 2 * ‖ξ‖ ^ 2 := by
      change 0 ≤ 1 - (1 / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2)) ∧
        1 - (1 / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2)) ≤ c₂ ^ 2 * ‖ξ‖ ^ 2
      exact ⟨hv₀.1, hv₀.2.trans hdsq₀⟩
    have hv₁' : 0 ≤ 1 - v₁ ∧ 1 - v₁ ≤ c₂ ^ 2 * ‖ξ‖ ^ 2 := by
      change 0 ≤ 1 - (1 / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2)) ∧
        1 - (1 / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2)) ≤ c₂ ^ 2 * ‖ξ‖ ^ 2
      exact ⟨hv₁.1, hv₁.2.trans hdsq₁⟩
    have hvdiff : |v₀ - v₁| ≤ 2 * c₂ ^ 2 * ‖ξ‖ ^ 2 := by
      calc
        |v₀ - v₁| = |(v₀ - 1) + (1 - v₁)| := by congr 1; ring
        _ ≤ |v₀ - 1| + |1 - v₁| := abs_add_le _ _
        _ = (1 - v₀) + (1 - v₁) := by
          rw [abs_of_nonpos (by linarith [hv₀'.1]), abs_of_nonneg hv₁'.1]
          ring
        _ ≤ c₂ ^ 2 * ‖ξ‖ ^ 2 + c₂ ^ 2 * ‖ξ‖ ^ 2 :=
          add_le_add hv₀'.2 hv₁'.2
        _ = 2 * c₂ ^ 2 * ‖ξ‖ ^ 2 := by ring
    have hvalue₀ := section3_graph_value_quadratic_bound hgeom hc₂ (i := 0) hξ
    have hvalue₁ := section3_graph_value_quadratic_bound hgeom hc₂ (i := 1) hξ
    have hvalues : |h 0 ξ + h 1 ξ| ≤ 2 * c₂ * ‖ξ‖ ^ 2 := by
      calc
        |h 0 ξ + h 1 ξ| ≤ |h 0 ξ| + |h 1 ξ| := abs_add_le _ _
        _ ≤ c₂ * ‖ξ‖ ^ 2 + c₂ * ‖ξ‖ ^ 2 := add_le_add hvalue₀ hvalue₁
        _ = 2 * c₂ * ‖ξ‖ ^ 2 := by ring
    have hpqsum : p + q = h 0 ξ + h 1 ξ + γ * (v₀ - v₁) := by
      dsimp [p, q, v₀, v₁]
      ring
    have hnum : |p + q| ≤ (2 * c₂ + 2 * γ * c₂ ^ 2) * ‖ξ‖ ^ 2 := by
      rw [hpqsum]
      calc
        |h 0 ξ + h 1 ξ + γ * (v₀ - v₁)| ≤
            |h 0 ξ + h 1 ξ| + |γ * (v₀ - v₁)| := abs_add_le _ _
        _ ≤ 2 * c₂ * ‖ξ‖ ^ 2 + γ * (2 * c₂ ^ 2 * ‖ξ‖ ^ 2) := by
          apply add_le_add hvalues
          rw [abs_mul, abs_of_pos hγpos]
          exact mul_le_mul_of_nonneg_left hvdiff hγpos.le
        _ = (2 * c₂ + 2 * γ * c₂ ^ 2) * ‖ξ‖ ^ 2 := by ring
    have hrat : |p + q| / (p - q) ≤ M * (c₂ / γ + c₂ ^ 2) * ‖ξ‖ ^ 2 := by
      calc
        |p + q| / (p - q) = |p + q| * (1 / (p - q)) := by ring
        _ ≤ ((2 * c₂ + 2 * γ * c₂ ^ 2) * ‖ξ‖ ^ 2) * (M / (2 * γ)) :=
          mul_le_mul hnum hinv (by positivity) (by positivity)
        _ = M * (c₂ / γ + c₂ ^ 2) * ‖ξ‖ ^ 2 := by
          field_simp [ne_of_gt hγpos]
    have hcoefB : M * (c₂ / γ + c₂ ^ 2) ≤ C := by
      have hinvγ : 1 / γ ≤ 1 / γ₀ := one_div_le_one_div_of_le hγ₀ hγ
      have hterm₀ : c₂ / γ + c₂ ^ 2 ≤ c₂ / γ₀ + c₂ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hinvγ hc₂.le
        calc
          c₂ / γ + c₂ ^ 2 = c₂ * (1 / γ) + c₂ ^ 2 := by ring
          _ ≤ c₂ * (1 / γ₀) + c₂ ^ 2 := add_le_add hmul (le_refl (c₂ ^ 2))
          _ = c₂ / γ₀ + c₂ ^ 2 := by ring
      have hterm₁ : c₂ / γ₀ + c₂ ^ 2 ≤
          1 / γ₀ + c₂ / γ₀ + c₂ ^ 2 + 1 := by
        calc
          c₂ / γ₀ + c₂ ^ 2 ≤ 1 / γ₀ + (c₂ / γ₀ + c₂ ^ 2) :=
            le_add_of_nonneg_left (by positivity)
          _ = 1 / γ₀ + c₂ / γ₀ + c₂ ^ 2 := by ring
          _ ≤ 1 / γ₀ + c₂ / γ₀ + c₂ ^ 2 + 1 :=
            le_add_of_nonneg_right (by norm_num)
      dsimp [C, M]
      exact mul_le_mul_of_nonneg_left (hterm₀.trans hterm₁) (Real.sqrt_nonneg _)
    have hratC : |p + q| / (p - q) ≤ C * ‖ξ‖ ^ 2 := by
      exact hrat.trans (mul_le_mul_of_nonneg_right hcoefB (sq_nonneg ‖ξ‖))
    have hBnum : p * g 1 ξ - q * g 0 ξ = -(p + q) * g 0 ξ := by
      rw [hanti]
      ring
    have hBeq : |B| = (|p + q| / (p - q)) * |g 0 ξ| := by
      calc
        |B| = |p * g 1 ξ - q * g 0 ξ| / (p - q) := by
          dsimp [B]
          rw [abs_div, abs_of_pos hpq]
        _ = |p + q| * |g 0 ξ| / (p - q) := by
          rw [hBnum, abs_mul, abs_neg]
        _ = (|p + q| / (p - q)) * |g 0 ξ| := by ring
    have hB : |B| ≤ C * ‖ξ‖ ^ 2 * |g 0 ξ| := by
      rw [hBeq]
      calc
        (|p + q| / (p - q)) * |g 0 ξ| ≤
            (C * ‖ξ‖ ^ 2) * |g 0 ξ| :=
          mul_le_mul_of_nonneg_right hratC (abs_nonneg _)
        _ = C * ‖ξ‖ ^ 2 * |g 0 ξ| := by ring
    exact ⟨hA, hB⟩

end PaperFormalization.Internal
