module

public import PaperFormalization.Internal.Section3PlanStatementsD
public import PaperFormalization.Internal.Section3AffineGeometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set

/-! # Section 3 admissible patch geometry

Scale facts at an admissible centre (`‖ξ‖ + 2r ≤ R`) and the proof of `section3_patch_geometry_statement`. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- Scalar facts about the Section 3 scale `r = √(ε + ‖ξ‖²)/4` at an admissible centre. -/
theorem section3_scale_basic {d : ℕ} {ε R : ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hε : 0 < ε) (hlegal : ‖ξ‖ + 2 * section3Scale ε ξ ≤ R) :
    0 < section3Scale ε ξ ∧ 16 * section3Scale ε ξ ^ 2 = ε + ‖ξ‖ ^ 2 ∧
      ‖ξ‖ ≤ 4 * section3Scale ε ξ ∧ ε ≤ 16 * section3Scale ε ξ ^ 2 ∧
      section3Scale ε ξ ≤ R / 2 := by
  have hr : section3Scale ε ξ = Real.sqrt (ε + ‖ξ‖ ^ 2) / 4 := rfl
  have hrpos : 0 < section3Scale ε ξ := by
    rw [hr]
    exact div_pos (Real.sqrt_pos.2 (by positivity)) (by norm_num)
  have h16 : 16 * section3Scale ε ξ ^ 2 = ε + ‖ξ‖ ^ 2 := by
    rw [hr, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ ε + ‖ξ‖ ^ 2 by positivity)]
    ring
  have hξ : ‖ξ‖ ≤ 4 * section3Scale ε ξ := by
    nlinarith [norm_nonneg ξ]
  refine ⟨hrpos, h16, hξ, ?_, ?_⟩
  · nlinarith [sq_nonneg ‖ξ‖]
  · linarith [norm_nonneg ξ]

/-- Points of the `2r` patch around an admissible centre lie in `ball 0 R` with `‖t‖ ≤ 6r`. -/
theorem section3_patch_point {d : ℕ} {R r : ℝ} {ξ t : EuclideanSpace ℝ (Fin d)}
    (hξr : ‖ξ‖ ≤ 4 * r) (hlegal : ‖ξ‖ + 2 * r ≤ R) (ht : t ∈ Metric.ball ξ (2 * r)) :
    ‖t‖ < ‖ξ‖ + 2 * r ∧ t ∈ Metric.ball 0 R ∧ ‖t‖ ≤ 6 * r := by
  have hdist : ‖t - ξ‖ < 2 * r := by simpa [Metric.mem_ball, dist_eq_norm] using ht
  have htri : ‖t‖ - ‖ξ‖ ≤ ‖t - ξ‖ := norm_sub_norm_le t ξ
  have hlt : ‖t‖ < ‖ξ‖ + 2 * r := by linarith
  refine ⟨hlt, ?_, by linarith⟩
  rw [Metric.mem_ball, dist_zero_right]
  linarith

theorem section3_patch_geometry : section3_patch_geometry_statement := by
  intro d R c₁ c₂ hR hc₁ hc₂
  have hμ0 : 0 < min 1 (c₁ / 9) := lt_min one_pos (by positivity)
  have hμ1 : min 1 (c₁ / 9) ≤ 1 := min_le_left _ _
  have hμc : min 1 (c₁ / 9) ≤ c₁ / 9 := min_le_right _ _
  refine ⟨7 * min 1 (c₁ / 9), 16 + 72 * c₂, by positivity, by linarith, ?_⟩
  intro ε h ξ hε hg _hξ r hlegal
  have hb := section3_scale_basic (R := R) hε hlegal
  have hrpos : 0 < r := hb.1
  have h16 : 16 * r ^ 2 = ε + ‖ξ‖ ^ 2 := hb.2.1
  have hξr : ‖ξ‖ ≤ 4 * r := hb.2.2.1
  have hε16 : ε ≤ 16 * r ^ 2 := hb.2.2.2.1
  have hrR : r ≤ R / 2 := hb.2.2.2.2
  have hsub : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R := fun t ht =>
    (section3_patch_point hξr hlegal ht).2.1
  refine ⟨hrpos, hξr, hε16, hrR, hsub, ?_, ?_, ?_⟩
  · refine ⟨Metric.mem_ball_self hR, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg]
    exact hξr
  · intro t ht
    refine ⟨hsub ht, ?_⟩
    rw [Metric.mem_closedBall]
    have : dist t ξ < 2 * r := ht
    linarith
  · intro t ht
    obtain ⟨-, htR, ht6⟩ := section3_patch_point hξr hlegal ht
    have hsep : c₁ * ‖t‖ ^ 2 ≤ h 0 t - h 1 t := hg.2.1 t htR
    have hq0 : |h 0 t| ≤ c₂ * ‖t‖ ^ 2 := section3_graph_value_quadratic_bound hg hc₂ htR
    have hq1 : |h 1 t| ≤ c₂ * ‖t‖ ^ 2 := section3_graph_value_quadratic_bound hg hc₂ htR
    have ht36 : ‖t‖ ^ 2 ≤ 36 * r ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg t) ht6 2
      nlinarith
    refine ⟨ht6, ?_, ?_⟩
    · by_cases hξ3 : ‖ξ‖ ≤ 3 * r
      · have hε7 : 7 * r ^ 2 ≤ ε := by
          nlinarith [mul_self_le_mul_self (norm_nonneg ξ) hξ3]
        have : 0 ≤ c₁ * ‖t‖ ^ 2 := by positivity
        nlinarith [mul_nonneg (sub_nonneg.2 hμ1) (sq_nonneg r)]
      · have hξ3' : 3 * r < ‖ξ‖ := lt_of_not_ge hξ3
        have hdist : ‖t - ξ‖ < 2 * r := by
          simpa [Metric.mem_ball, dist_eq_norm] using ht
        have htri : ‖ξ‖ - ‖t‖ ≤ ‖ξ - t‖ := norm_sub_norm_le ξ t
        rw [norm_sub_rev] at htri
        have ht3 : ‖ξ‖ ≤ 3 * ‖t‖ := by linarith
        have ht9 : ‖ξ‖ ^ 2 ≤ 9 * ‖t‖ ^ 2 := by
          nlinarith [mul_self_le_mul_self (norm_nonneg ξ) ht3]
        have hlow : min 1 (c₁ / 9) * (ε + ‖ξ‖ ^ 2) ≤ ε + c₁ * ‖t‖ ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.2 hμ1) hε.le,
            mul_nonneg hμ0.le (sub_nonneg.2 ht9),
            mul_nonneg (sub_nonneg.2 hμc) (sq_nonneg ‖t‖)]
        have hlow' : min 1 (c₁ / 9) * (16 * r ^ 2) ≤ ε + c₁ * ‖t‖ ^ 2 := by
          rw [h16]; exact hlow
        nlinarith [mul_nonneg hμ0.le (sq_nonneg r), hlow']
    · have habs : h 0 t - h 1 t ≤ |h 0 t| + |h 1 t| := by
        have := le_abs_self (h 0 t)
        have := neg_abs_le (h 1 t)
        linarith
      nlinarith [mul_le_mul_of_nonneg_left ht36 hc₂.le]

end PaperFormalization.Internal
