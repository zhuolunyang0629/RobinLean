module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp

/-! # Section 5 reduced data bounds (Lemma 5.5): weight lemmas -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

theorem section5_rd_weight_le (μ ε R r α e j c f : ℝ) (hμ : 0 < μ) (hε : 0 < ε)
    (hr : 0 < r) (hrR : r < R) (hj : j ≤ 1) (hexp : 0 ≤ e + j - 1 - α) (hc : 0 ≤ c)
    (hf : f ≤ c * r ^ e * ((ε + r ^ 2) ^ (1 / 2 : ℝ)) ^ j) :
    f / μ / (r ^ α * (ε / μ + r ^ 2) ^ (1 - 1 / 2 : ℝ)) ≤
      c * (Real.sqrt (max μ 1) / μ) * R ^ (e + j - 1 - α) := by
  set M : ℝ := max μ 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMμ : μ ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  set s : ℝ := (ε + r ^ 2) ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  have hsr : r ≤ s := by
    have : r = (r ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le]
    rw [hs]
    nth_rewrite 1 [this]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  set D : ℝ := (ε / μ + r ^ 2) ^ (1 - 1 / 2 : ℝ) with hD
  have hD0 : 0 < D := Real.rpow_pos_of_pos (by positivity) _
  have hDs : s / Real.sqrt M ≤ D := by
    have h1 : (ε + r ^ 2) / M ≤ ε / μ + r ^ 2 := by
      rw [div_le_iff₀ hM0]
      have : ε / μ * M ≥ ε := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hμ]
        nlinarith
      have : r ^ 2 * M ≥ r ^ 2 := by nlinarith [sq_nonneg r]
      nlinarith
    have h2 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [hD, h2, hs, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_div' _ hM0.le]
    exact Real.sqrt_le_sqrt h1
  have hsqrt0 : 0 < Real.sqrt M := Real.sqrt_pos.2 hM0
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr _
  have hden : r ^ α * (s / Real.sqrt M) ≤ r ^ α * D := mul_le_mul_of_nonneg_left hDs hrα.le
  have hpos : 0 < r ^ α * (s / Real.sqrt M) := by positivity
  have hf0 : f / μ ≤ c * r ^ e * s ^ j / μ := div_le_div_of_nonneg_right hf hμ.le
  calc f / μ / (r ^ α * D) ≤ (c * r ^ e * s ^ j / μ) / (r ^ α * (s / Real.sqrt M)) := by
        apply div_le_div₀ (by
          have : 0 ≤ c * r ^ e * s ^ j := by positivity
          positivity) hf0 hpos hden
    _ = c * (Real.sqrt M / μ) * (r ^ (e - α) * s ^ (j - 1)) := by
        rw [Real.rpow_sub hr, Real.rpow_sub hs0, Real.rpow_one]
        field_simp
    _ ≤ c * (Real.sqrt M / μ) * (r ^ (e - α) * r ^ (j - 1)) := by
        have h1 : s ^ (j - 1) ≤ r ^ (j - 1) := Real.rpow_le_rpow_of_nonpos hr hsr (by linarith)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
          (by positivity)
    _ = c * (Real.sqrt M / μ) * r ^ (e + j - 1 - α) := by
        rw [← Real.rpow_add hr]; congr 2; ring
    _ ≤ c * (Real.sqrt M / μ) * R ^ (e + j - 1 - α) := by
        gcongr

theorem section5_rd_weighted_pointwise (μ ε R r σ σ' θ K c1 c2 c3 c4 c5 fF fG1 fG2 : ℝ)
    (hμ : 0 < μ) (hε : 0 < ε) (hr : 0 < r) (hrR : r < R) (hK : 0 ≤ K)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4) (hc5 : 0 ≤ c5)
    (hσ'0 : 0 ≤ σ') (hσ'1 : σ' < 1) (hσ'σ : σ' ≤ σ) (hσ'θ : σ' ≤ θ)
    (hF0 : 0 ≤ fF) (hG10 : 0 ≤ fG1) (hG20 : 0 ≤ fG2)
    (hF : fF ≤ (c1 * K) * r ^ (1 : ℝ) * ((ε + r ^ 2) ^ (1 / 2 : ℝ)) ^ (1 : ℝ) +
      (c2 * K) * r ^ (2 + σ) * ((ε + r ^ 2) ^ (1 / 2 : ℝ)) ^ (-1 : ℝ))
    (hG1 : fG1 ≤ (c3 * K) * r ^ (0 : ℝ) * ((ε + r ^ 2) ^ (1 / 2 : ℝ)) ^ (1 : ℝ) +
      (c4 * K) * r ^ (2 : ℝ) * ((ε + r ^ 2) ^ (1 / 2 : ℝ)) ^ (0 : ℝ))
    (hG2 : fG2 ≤ (c5 * K) * r ^ θ * ((ε + r ^ 2) ^ (1 / 2 : ℝ)) ^ (0 : ℝ)) :
    fF / μ / (r ^ σ' * (ε / μ + r ^ 2) ^ (1 - 1 / 2 : ℝ)) ≤
      K * (Real.sqrt (max μ 1) / μ) * (c1 * R ^ (1 + 1 - 1 - σ') + c2 * R ^ (2 + σ + -1 - 1 - σ')) ∧
    (fG1 + fG2) / μ / (r ^ (σ' - 1) * (ε / μ + r ^ 2) ^ (1 - 1 / 2 : ℝ)) ≤
      K * (Real.sqrt (max μ 1) / μ) *
        (c3 * R ^ (0 + 1 - 1 - (σ' - 1)) + c4 * R ^ (2 + 0 - 1 - (σ' - 1)) +
          c5 * R ^ (θ + 0 - 1 - (σ' - 1))) := by
  have hD : 0 < r ^ σ' * (ε / μ + r ^ 2) ^ (1 - 1 / 2 : ℝ) := by positivity
  have hD' : 0 < r ^ (σ' - 1) * (ε / μ + r ^ 2) ^ (1 - 1 / 2 : ℝ) := by positivity
  have w1 := section5_rd_weight_le μ ε R r σ' 1 1 (c1 * K) _ hμ hε hr hrR le_rfl
    (by linarith) (by positivity) (le_refl _)
  have w2 := section5_rd_weight_le μ ε R r σ' (2 + σ) (-1) (c2 * K) _ hμ hε hr hrR (by norm_num)
    (by linarith) (by positivity) (le_refl _)
  have w3 := section5_rd_weight_le μ ε R r (σ' - 1) 0 1 (c3 * K) _ hμ hε hr hrR le_rfl
    (by linarith) (by positivity) (le_refl _)
  have w4 := section5_rd_weight_le μ ε R r (σ' - 1) 2 0 (c4 * K) _ hμ hε hr hrR (by norm_num)
    (by linarith) (by positivity) (le_refl _)
  have w5 := section5_rd_weight_le μ ε R r (σ' - 1) θ 0 (c5 * K) _ hμ hε hr hrR (by norm_num)
    (by linarith) (by positivity) (le_refl _)
  constructor
  · have h1 : fF / μ / (r ^ σ' * (ε / μ + r ^ 2) ^ (1 - 1 / 2 : ℝ)) ≤
        ((c1 * K) * r ^ (1 : ℝ) * ((ε + r ^ 2) ^ (1 / 2 : ℝ)) ^ (1 : ℝ) +
          (c2 * K) * r ^ (2 + σ) * ((ε + r ^ 2) ^ (1 / 2 : ℝ)) ^ (-1 : ℝ)) / μ /
            (r ^ σ' * (ε / μ + r ^ 2) ^ (1 - 1 / 2 : ℝ)) := by gcongr
    rw [add_div, add_div] at h1
    linarith [w1, w2, h1, (by ring : (c1 * K) * (Real.sqrt (max μ 1) / μ) * R ^ (1 + 1 - 1 - σ') +
      (c2 * K) * (Real.sqrt (max μ 1) / μ) * R ^ (2 + σ + -1 - 1 - σ') =
      K * (Real.sqrt (max μ 1) / μ) * (c1 * R ^ (1 + 1 - 1 - σ') + c2 * R ^ (2 + σ + -1 - 1 - σ')))]
  · have h1 : (fG1 + fG2) / μ / (r ^ (σ' - 1) * (ε / μ + r ^ 2) ^ (1 - 1 / 2 : ℝ)) ≤
        (c3 * K) * r ^ (0 : ℝ) * ((ε + r ^ 2) ^ (1 / 2 : ℝ)) ^ (1 : ℝ) / μ /
            (r ^ (σ' - 1) * (ε / μ + r ^ 2) ^ (1 - 1 / 2 : ℝ)) +
        (c4 * K) * r ^ (2 : ℝ) * ((ε + r ^ 2) ^ (1 / 2 : ℝ)) ^ (0 : ℝ) / μ /
            (r ^ (σ' - 1) * (ε / μ + r ^ 2) ^ (1 - 1 / 2 : ℝ)) +
        (c5 * K) * r ^ θ * ((ε + r ^ 2) ^ (1 / 2 : ℝ)) ^ (0 : ℝ) / μ /
            (r ^ (σ' - 1) * (ε / μ + r ^ 2) ^ (1 - 1 / 2 : ℝ)) := by
      calc (fG1 + fG2) / μ / (r ^ (σ' - 1) * (ε / μ + r ^ 2) ^ (1 - 1 / 2 : ℝ)) ≤
          (((c3 * K) * r ^ (0 : ℝ) * ((ε + r ^ 2) ^ (1 / 2 : ℝ)) ^ (1 : ℝ) +
            (c4 * K) * r ^ (2 : ℝ) * ((ε + r ^ 2) ^ (1 / 2 : ℝ)) ^ (0 : ℝ)) +
            (c5 * K) * r ^ θ * ((ε + r ^ 2) ^ (1 / 2 : ℝ)) ^ (0 : ℝ)) / μ /
              (r ^ (σ' - 1) * (ε / μ + r ^ 2) ^ (1 - 1 / 2 : ℝ)) := by gcongr
        _ = _ := by ring
    linarith [w3, w4, w5, h1, (by ring : (c3 * K) * (Real.sqrt (max μ 1) / μ) * R ^ (0 + 1 - 1 - (σ' - 1)) +
      (c4 * K) * (Real.sqrt (max μ 1) / μ) * R ^ (2 + 0 - 1 - (σ' - 1)) +
      (c5 * K) * (Real.sqrt (max μ 1) / μ) * R ^ (θ + 0 - 1 - (σ' - 1)) =
      K * (Real.sqrt (max μ 1) / μ) * (c3 * R ^ (0 + 1 - 1 - (σ' - 1)) +
        c4 * R ^ (2 + 0 - 1 - (σ' - 1)) + c5 * R ^ (θ + 0 - 1 - (σ' - 1))))]


-- per-t assembly (needs PA content)

theorem section5_rd_weight_aesm {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : AEMeasurable f ν) (c σ s : ℝ) :
    AEStronglyMeasurable (fun t => f t / (‖t‖ ^ σ * (c + ‖t‖ ^ 2) ^ (1 - s))) ν := by
  have h1 : Measurable (fun t : EuclideanSpace ℝ (Fin d) => ‖t‖ ^ σ * (c + ‖t‖ ^ 2) ^ (1 - s)) :=
    (measurable_norm.pow_const σ).mul ((measurable_const.add (measurable_norm.pow_const 2)).pow_const _)
  exact (hf.div h1.aemeasurable).aestronglyMeasurable

end PaperFormalization.Internal
