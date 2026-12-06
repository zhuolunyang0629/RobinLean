module

public import PaperFormalization.Internal.Section7MainGeoRCap
public import PaperFormalization.Internal.Section7MainGeoCFrame
public import PaperFormalization.Frozen.Section5QuadraticGap
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # Theorem 1.2, geometry of the unit configuration: the graphs `±h(‖t‖)`, `h(s) = 1 − √(1 − s²)`

`C³` regularity, gradient `±t/√(1 − ‖t‖²)`, first-order vanishing at `0`, the cap algebra
`2h(s) − s² = (1 − √(1 − s²))² ∈ [0, s⁴]`, and Section 5's quadratic gap condition (μ = 1). -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

section

/-- `h(‖t‖) = 1 − √(1 − ‖t‖²)` is `C³` on the unit ball. -/
theorem section7_geoC_hgr_contDiffOn {d : ℕ} :
    ContDiffOn ℝ 3 (fun t : EuclideanSpace ℝ (Fin d) => t7hgr ‖t‖) (Metric.ball 0 1) := by
  have := section7_geoR_cap_contDiffOn (d := d) (ρ := 1) one_pos
  simpa only [one_pow] using this

/-- The signed graph `±h(‖t‖)` of the unit configuration. -/
noncomputable def section7_geoC_sgr (d : ℕ) (i : Fin 2) (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if i = 0 then t7hgr ‖t‖ else -t7hgr ‖t‖

theorem section7_geoC_sgr_contDiffOn {d : ℕ} (i : Fin 2) :
    ContDiffOn ℝ 3 (fun t : EuclideanSpace ℝ (Fin d) => if i = 0 then t7hgr ‖t‖ else -t7hgr ‖t‖)
      (Metric.ball 0 1) := by
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    exact section7_geoC_hgr_contDiffOn
  · simp only [hi, ↓reduceIte]
    exact section7_geoC_hgr_contDiffOn.neg

/-- Derivative of `h(‖t‖)` inside the unit ball. -/
theorem section7_geoC_hgr_hasFDerivAt {d : ℕ} {t : EuclideanSpace ℝ (Fin d)} (ht : ‖t‖ < 1) :
    HasFDerivAt (fun t : EuclideanSpace ℝ (Fin d) => t7hgr ‖t‖)
      (InnerProductSpace.toDual ℝ _ ((1 / Real.sqrt (1 - ‖t‖ ^ 2)) • t)) t := by
  have h1 : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin d) => 1 - ‖t‖ ^ 2)
      (-(2 • innerSL ℝ t)) t :=
    (hasStrictFDerivAt_norm_sq t).hasFDerivAt.const_sub 1
  have hpos : (1 - ‖t‖ ^ 2) ≠ 0 := by
    have := norm_nonneg t
    nlinarith
  have h2 := (h1.sqrt hpos).const_sub 1
  convert h2 using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply_apply]
  have hr : Real.sqrt (1 - ‖t‖ ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by
    have := norm_nonneg t
    nlinarith)
  field_simp
  ring

/-- Gradient of a graph datum agreeing with `±h(‖t‖)` on `B(0, R₀)`, `R₀ ≤ 1`. -/
theorem section7_geoC_graph_hasGradientAt {d : ℕ} {R₀ : ℝ} (hR₀ : R₀ ≤ 1)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin 2)
    (hq : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
      q t = if i = 0 then t7hgr ‖t‖ else -t7hgr ‖t‖)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀) :
    HasGradientAt q (((if i = 0 then (1 : ℝ) else -1) * (1 / Real.sqrt (1 - ‖t‖ ^ 2))) • t) t := by
  have ht1 : ‖t‖ < 1 := lt_of_lt_of_le (mem_ball_zero_iff.1 ht) hR₀
  have hev : q =ᶠ[nhds t] (fun t => if i = 0 then t7hgr ‖t‖ else -t7hgr ‖t‖) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) hq
  rw [hasGradientAt_iff_hasFDerivAt]
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  have hf := section7_geoC_hgr_hasFDerivAt ht1
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte, one_mul]
    exact hf
  · simp only [hi, ↓reduceIte]
    convert hf.neg using 1
    rw [mul_smul, neg_one_smul, map_neg]

/-- A graph datum agreeing with `±h(‖t‖)` on `B(0, R₀)` vanishes to first order at `0`. -/
theorem section7_geoC_graph_zero {d : ℕ} {R₀ : ℝ} (hR₀0 : 0 < R₀) (hR₀ : R₀ ≤ 1)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin 2)
    (hq : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
      q t = if i = 0 then t7hgr ‖t‖ else -t7hgr ‖t‖) :
    q 0 = 0 ∧ HasFDerivAt q (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 R₀ := Metric.mem_ball_self hR₀0
  refine ⟨?_, ?_⟩
  · rw [hq 0 h0]
    simp [t7hgr]
  · have := (section7_geoC_graph_hasGradientAt hR₀ q i hq h0).hasFDerivAt
    simpa using this

/-- `s^k ≤ s^a` for `0 ≤ s ≤ 1`, `0 ≤ a ≤ k`. -/
theorem section7_geoC_pow_le_rpow {s a : ℝ} {k : ℕ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : 0 ≤ a)
    (hak : a ≤ k) : s ^ k ≤ s ^ a := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge' hs0 hs1 ha hak

/-- The cap algebra: with `r = √(1 − s²)`, `2h(s) − s² = (1 − r)² ∈ [0, s⁴]` and `1 − r ≤ s²`. -/
theorem section7_geoC_cap_alg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 ≤ 1 - Real.sqrt (1 - s ^ 2) ∧ 1 - Real.sqrt (1 - s ^ 2) ≤ s ^ 2 ∧
      2 * t7hgr s - s ^ 2 = (1 - Real.sqrt (1 - s ^ 2)) ^ 2 := by
  have hpos : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hr0 := Real.sqrt_nonneg (1 - s ^ 2)
  have hr2 := Real.sq_sqrt hpos
  have hr1 : Real.sqrt (1 - s ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · nlinarith
  · simp only [t7hgr]
    nlinarith

end

section

/-- Section 5's quadratic gap condition (μ = 1) for graph data agreeing with `±h(‖t‖)` on `B(0, R₀)`. -/
theorem section7_geoC_quadratic_gap {d : ℕ} {R₀ : ℝ} (hR₀ : 0 < R₀) (hR₀1 : R₀ < 1) (σ : ℝ≥0)
    (hσ : 0 < σ) (hσ1 : σ < 1) (h : Fin 2 → Section4.section4C2Graph d R₀)
    (hh : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
      (h i).val t = if i = 0 then t7hgr ‖t‖ else -t7hgr ‖t‖) :
    Section5.section5_quadratic_gap hR₀ 1 one_pos σ hσ hσ1 h := by
  have hσ1' : (σ : ℝ) < 1 := hσ1
  have hσ0 : (0 : ℝ) ≤ σ := σ.2
  have hR2 : 0 < 1 - R₀ ^ 2 := by nlinarith
  have hr₀ : 0 < Real.sqrt (1 - R₀ ^ 2) := Real.sqrt_pos.2 hR2
  refine ⟨1 + 2 / Real.sqrt (1 - R₀ ^ 2), by positivity, fun t ht => ⟨?_, ?_⟩⟩
  · have hs := mem_ball_zero_iff.1 ht
    have hs0 := norm_nonneg t
    rw [hh 0 t ht, hh 1 t ht]
    simp only [section7_geoC_fin_one_ne_zero, ↓reduceIte]
    obtain ⟨hA, hB, halg⟩ := section7_geoC_cap_alg hs0 (hs.trans hR₀1)
    have e : t7hgr ‖t‖ - -t7hgr ‖t‖ - 1 * ‖t‖ ^ 2 = (1 - Real.sqrt (1 - ‖t‖ ^ 2)) ^ 2 := by
      rw [← halg]
      ring
    rw [e, abs_of_nonneg (sq_nonneg _)]
    have h4 : (1 - Real.sqrt (1 - ‖t‖ ^ 2)) ^ 2 ≤ ‖t‖ ^ 4 := by
      calc (1 - Real.sqrt (1 - ‖t‖ ^ 2)) ^ 2 ≤ (‖t‖ ^ 2) ^ 2 := pow_le_pow_left₀ hA hB 2
        _ = ‖t‖ ^ 4 := by ring
    have h5 : ‖t‖ ^ 4 ≤ ‖t‖ ^ (2 + (σ : ℝ)) :=
      section7_geoC_pow_le_rpow hs0 (hs.trans hR₀1).le (by positivity) (by push_cast; linarith)
    have h6 : 0 ≤ ‖t‖ ^ (2 + (σ : ℝ)) := Real.rpow_nonneg hs0 _
    have h7 : 0 ≤ 2 / Real.sqrt (1 - R₀ ^ 2) := by positivity
    nlinarith
  · have hs := mem_ball_zero_iff.1 ht
    have hs0 := norm_nonneg t
    have hs1 : ‖t‖ < 1 := hs.trans hR₀1
    rw [(section7_geoC_graph_hasGradientAt hR₀1.le _ 0 (hh 0) ht).gradient,
      (section7_geoC_graph_hasGradientAt hR₀1.le _ 1 (hh 1) ht).gradient]
    simp only [section7_geoC_fin_one_ne_zero, ↓reduceIte]
    rw [← sub_smul, ← sub_smul, norm_smul, Real.norm_eq_abs]
    obtain ⟨hA, hB, -⟩ := section7_geoC_cap_alg hs0 hs1
    have hpos : 0 < 1 - ‖t‖ ^ 2 := by nlinarith
    have hr : 0 < Real.sqrt (1 - ‖t‖ ^ 2) := Real.sqrt_pos.2 hpos
    have hrr : Real.sqrt (1 - R₀ ^ 2) ≤ Real.sqrt (1 - ‖t‖ ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have e : 1 * (1 / Real.sqrt (1 - ‖t‖ ^ 2)) - -1 * (1 / Real.sqrt (1 - ‖t‖ ^ 2)) - 2 * 1 =
        2 * (1 - Real.sqrt (1 - ‖t‖ ^ 2)) / Real.sqrt (1 - ‖t‖ ^ 2) := by
      field_simp
      ring
    rw [e, abs_of_nonneg (by positivity)]
    have hq : 2 * (1 - Real.sqrt (1 - ‖t‖ ^ 2)) / Real.sqrt (1 - ‖t‖ ^ 2) ≤
        2 / Real.sqrt (1 - R₀ ^ 2) * ‖t‖ ^ 2 := by
      rw [div_le_iff₀ hr]
      have hratio : 1 ≤ Real.sqrt (1 - ‖t‖ ^ 2) / Real.sqrt (1 - R₀ ^ 2) := (one_le_div hr₀).2 hrr
      have e2 : 2 / Real.sqrt (1 - R₀ ^ 2) * ‖t‖ ^ 2 * Real.sqrt (1 - ‖t‖ ^ 2) =
          2 * ‖t‖ ^ 2 * (Real.sqrt (1 - ‖t‖ ^ 2) / Real.sqrt (1 - R₀ ^ 2)) := by ring
      rw [e2]
      nlinarith [sq_nonneg ‖t‖]
    have h5 : ‖t‖ ^ 3 ≤ ‖t‖ ^ (1 + (σ : ℝ)) :=
      section7_geoC_pow_le_rpow hs0 hs1.le (by positivity) (by push_cast; linarith)
    have h6 : 0 ≤ ‖t‖ ^ (1 + (σ : ℝ)) := Real.rpow_nonneg hs0 _
    have h7 : 0 ≤ 2 / Real.sqrt (1 - R₀ ^ 2) := by positivity
    calc 2 * (1 - Real.sqrt (1 - ‖t‖ ^ 2)) / Real.sqrt (1 - ‖t‖ ^ 2) * ‖t‖
        ≤ 2 / Real.sqrt (1 - R₀ ^ 2) * ‖t‖ ^ 2 * ‖t‖ := mul_le_mul_of_nonneg_right hq hs0
      _ = 2 / Real.sqrt (1 - R₀ ^ 2) * ‖t‖ ^ 3 := by ring
      _ ≤ 2 / Real.sqrt (1 - R₀ ^ 2) * ‖t‖ ^ (1 + (σ : ℝ)) := mul_le_mul_of_nonneg_left h5 h7
      _ ≤ (1 + 2 / Real.sqrt (1 - R₀ ^ 2)) * ‖t‖ ^ (1 + (σ : ℝ)) := by nlinarith

end

end PaperFormalization.Internal

end
