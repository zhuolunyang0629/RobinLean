module

public import PaperFormalization.Frozen.Section3AverageL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Section 5 (Lemma 5.5): scalar and L² bookkeeping for the patch amplitude

`section5_pd_rpow_le` (`x^{β/2} ≤ k r^β` from `x ≤ k r²`, `k ≥ 1`, `β ≤ 1`), `section5_pd_weight_le`
(`ε + ‖t‖² ≤ 40 r²` on the doubled horizontal ball), conversions between the normalized average,
the L² norm and the integral of the square, and the ball volume comparison
`|B(0, ρ)| ≤ 6^d |B(ξ, r)|` for `ρ ≤ 6 r`. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- `x ^ (β/2) ≤ k r^β` when `x ≤ k r²`, `k ≥ 1`, `β ≤ 1`. -/
theorem section5_pd_rpow_le {x k r : ℝ} {β : ℝ≥0} (hβ : β ≤ 1) (hx : 0 ≤ x) (hk : 1 ≤ k)
    (hr : 0 < r) (hxk : x ≤ k * r ^ 2) : x ^ ((β : ℝ) / 2) ≤ k * r ^ (β : ℝ) := by
  have hb : (0 : ℝ) ≤ (β : ℝ) / 2 := by positivity
  have hb1 : (β : ℝ) / 2 ≤ 1 := by
    have : (β : ℝ) ≤ 1 := by exact_mod_cast hβ
    linarith
  calc x ^ ((β : ℝ) / 2) ≤ (k * r ^ 2) ^ ((β : ℝ) / 2) := Real.rpow_le_rpow hx hxk hb
    _ = k ^ ((β : ℝ) / 2) * r ^ (β : ℝ) := by
        rw [Real.mul_rpow (by linarith) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
        congr 1
        push_cast
        ring
    _ ≤ k * r ^ (β : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc k ^ ((β : ℝ) / 2) ≤ k ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk hb1
          _ = k := Real.rpow_one k

/-- On the doubled horizontal ball, `ε + ‖t‖² ≤ 40 r²` where `16 r² = ε + ‖ξ‖²`. -/
theorem section5_pd_weight_le {d : ℕ} {ε r : ℝ} {ξ t : EuclideanSpace ℝ (Fin d)}
    (hr2 : 16 * r ^ 2 = ε + ‖ξ‖ ^ 2) (hε : 0 ≤ ε) (ht : ‖t - ξ‖ < 2 * r) :
    ε + ‖t‖ ^ 2 ≤ 40 * r ^ 2 := by
  have h1 := norm_le_norm_add_norm_sub' t ξ
  have h6 : ‖t‖ ≤ ‖ξ‖ + 2 * r := by linarith
  have h7 : ‖t‖ ^ 2 ≤ (‖ξ‖ + 2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h6 2
  have h8 : (‖ξ‖ + 2 * r) ^ 2 ≤ 2 * ‖ξ‖ ^ 2 + 8 * r ^ 2 := by
    nlinarith [sq_nonneg (‖ξ‖ - 2 * r)]
  linarith

/-- Normalized L² average from an unnormalized bound. -/
theorem section5_pd_avg_le {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0∞} (h0 : volume S ≠ 0) (htop : volume S ≠ ∞)
    (hf : AEStronglyMeasurable f (volume.restrict S))
    (hK : eLpNorm f 2 (volume.restrict S) ≤ volume S ^ (2⁻¹ : ℝ) * K) :
    section3AverageL2 S f ≤ K := by
  unfold section3AverageL2
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num) f _ hf, smul_eq_mul]
  have h2 : (1 / (2 : ℝ≥0∞)).toReal = 2⁻¹ := by norm_num
  rw [h2]
  calc ((volume S)⁻¹) ^ (2⁻¹ : ℝ) * eLpNorm f 2 (volume.restrict S)
      ≤ ((volume S)⁻¹) ^ (2⁻¹ : ℝ) * (volume S ^ (2⁻¹ : ℝ) * K) := mul_le_mul_right hK _
    _ = K := by
      rw [← mul_assoc, ENNReal.inv_rpow, ENNReal.inv_mul_cancel, one_mul]
      · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) htop).ne'
      · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) htop

/-- The integral of the square is the square of the L² norm. -/
theorem section5_pd_lintegral_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = eLpNorm f 2 μ ^ (2 : ℝ) := by
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hf
  simpa using h1.symm

/-- L² norm from a bound on the integral of the square. -/
theorem section5_pd_eLpNorm_le_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {K M : ℝ≥0∞}
    (h : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ ≤ K ^ (2 : ℝ) * M) :
    eLpNorm f 2 μ ≤ M ^ (2⁻¹ : ℝ) * K := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  calc (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ (K ^ (2 : ℝ) * M) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = M ^ (2⁻¹ : ℝ) * K := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num [mul_comm]

/-- Ball volume comparison: `|B(0, ρ)| ≤ 6^d |B(ξ, r)|` for `ρ ≤ 6 r`. -/
theorem section5_pd_ball_volume_le {d : ℕ} {ρ r : ℝ} (hr : 0 < r) (hρ : ρ ≤ 6 * r)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ) ≤
      ENNReal.ofReal (6 ^ d) * volume (Metric.ball ξ r) := by
  calc volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ)
      ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (6 * r)) :=
        measure_mono (Metric.ball_subset_ball hρ)
    _ = ENNReal.ofReal (6 ^ d) * volume (Metric.ball ξ r) := by
        rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin d))
          (by positivity : (0 : ℝ) < 6 * r), Measure.addHaar_ball_of_pos volume ξ hr,
          finrank_euclideanSpace_fin, mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]

end PaperFormalization.Internal
