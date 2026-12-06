module

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
public import PaperFormalization.Internal.NormCharacterization

/-! Algebraic bounds for the two Section 4 graph scales and their frozen cross-term. -/

set_option autoImplicit false

public section

open scoped ENNReal NNReal ContDiff
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

/-- Pointwise first derivative bounds from the second and third terms of the C² norm. -/
theorem section4_c2_graph_deriv_norm_bounds
    {d : ℕ} {R : ℝ} (σ : ℝ≥0) (h : section4C2Graph d R)
    (M : ℝ) (hM : 0 ≤ M)
    (hNorm : section4C2HolderNorm σ h = ENNReal.ofReal M)
    (hderiv0 : HasFDerivAt h.val (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Metric.ball 0 R) :
    ‖fderiv ℝ h.val t‖ ≤ M * ‖t‖ ∧ ‖fderiv ℝ h.val t‖ ≤ M := by
  have hsup1 : Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ h.val) ≤ ENNReal.ofReal M := by
    exact (section4C2HolderNorm_second_le σ h).trans_eq hNorm
  have hsup2 : Section3.section3SupNorm (Metric.ball 0 R)
      (fderiv ℝ (fderiv ℝ h.val)) ≤ ENNReal.ofReal M := by
    exact (section4C2HolderNorm_third_le σ h).trans_eq hNorm
  have hpoint1 {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 R) :
      ‖fderiv ℝ h.val x‖ ≤ M := by
    have hp : ENNReal.ofReal ‖fderiv ℝ h.val x‖ ≤
        Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ h.val) := by
      simpa [Section3.section3SupNorm] using
        (le_iSup (fun y : {y : EuclideanSpace ℝ (Fin d) // y ∈ Metric.ball 0 R} =>
          ENNReal.ofReal ‖fderiv ℝ h.val y‖) ⟨x, hx⟩)
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp (hp.trans hsup1)
  have hpoint2 {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 R) :
      ‖fderiv ℝ (fderiv ℝ h.val) x‖ ≤ M := by
    have hp : ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ h.val) x‖ ≤
        Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ (fderiv ℝ h.val)) := by
      simpa [Section3.section3SupNorm] using
        (le_iSup (fun y : {y : EuclideanSpace ℝ (Fin d) // y ∈ Metric.ball 0 R} =>
          ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ h.val) y‖) ⟨x, hx⟩)
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp (hp.trans hsup2)
  have hsupDeriv : ‖fderiv ℝ h.val t‖ ≤ M := hpoint1 ht
  let s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖t‖
  have htR : ‖t‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using ht
  have htS : t ∈ s := by simp [s]
  have h0S : (0 : EuclideanSpace ℝ (Fin d)) ∈ s := by simp [s]
  have hball (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ s) : x ∈ Metric.ball 0 R := by
    have hxnorm : ‖x‖ ≤ ‖t‖ := by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hx
    exact Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hxnorm.trans_lt htR)
  have hdiffOn : ContDiffOn ℝ 1 (fderiv ℝ h.val) (Metric.ball 0 R) :=
    h.property.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hdiff (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ s) :
      DifferentiableAt ℝ (fderiv ℝ h.val) x :=
    (hdiffOn.differentiableOn_one x (hball x hx)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hball x hx))
  have hbound (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ s) :
      ‖fderiv ℝ (fderiv ℝ h.val) x‖ ≤ M := hpoint2 (hball x hx)
  have hmv : ‖fderiv ℝ h.val t - fderiv ℝ h.val 0‖ ≤ M * ‖t - 0‖ :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖t‖).norm_image_sub_le_of_norm_fderiv_le
      (f := fun x => fderiv ℝ h.val x) (x := 0) (y := t) hdiff hbound h0S htS
  have hderiv0' : fderiv ℝ h.val 0 = 0 := hderiv0.fderiv
  constructor
  · simpa [hderiv0', sub_zero] using hmv
  · exact hsupDeriv


/-- Uniform coefficient for the Section 4 cross-term and trace estimates. -/
noncomputable def section4BoundsConstant (γ : ℝ) (M : Fin 2 → ℝ) : ℝ :=
  1 + 2 * (M 0 + M 1) +
    (2 / γ) * (Real.sqrt (1 + M 0 ^ 2) + Real.sqrt (1 + M 1 ^ 2)) +
    (M 0 ^ 2 + M 1 ^ 2) / (2 * γ)

/-- Positivity and the three coefficient bounds encoded by `section4BoundsConstant`. -/
theorem section4_bounds_constant_facts (γ : ℝ) (M : Fin 2 → ℝ)
    (hγ : 0 < γ) (hM : ∀ i, 0 ≤ M i) :
    0 < section4BoundsConstant γ M ∧
    1 ≤ section4BoundsConstant γ M ∧
    2 * (M 0 + M 1) ≤ section4BoundsConstant γ M ∧
    (2 / γ) * (Real.sqrt (1 + M 0 ^ 2) + Real.sqrt (1 + M 1 ^ 2)) ≤ section4BoundsConstant γ M ∧
    (M 0 ^ 2 + M 1 ^ 2) / (2 * γ) ≤ section4BoundsConstant γ M := by
  have hm0 : 0 ≤ M 0 := hM 0
  have hm1 : 0 ≤ M 1 := hM 1
  have hroot0 : 0 ≤ Real.sqrt (1 + M 0 ^ 2) := Real.sqrt_nonneg _
  have hroot1 : 0 ≤ Real.sqrt (1 + M 1 ^ 2) := Real.sqrt_nonneg _
  have hsum : 0 ≤ 2 * (M 0 + M 1) := mul_nonneg (by norm_num) (add_nonneg hm0 hm1)
  have hroot : 0 ≤ (2 / γ) * (Real.sqrt (1 + M 0 ^ 2) + Real.sqrt (1 + M 1 ^ 2)) :=
    mul_nonneg (by positivity) (add_nonneg hroot0 hroot1)
  have hquad : 0 ≤ (M 0 ^ 2 + M 1 ^ 2) / (2 * γ) := by
    apply div_nonneg
    · exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    · positivity
  dsimp [section4BoundsConstant]
  constructor <;> try constructor <;> try constructor <;> try constructor
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

/-- The frozen coefficient `c` in Lemma 4.1. -/
noncomputable def section4BoundsCrossTerm {d : ℕ} {R : ℝ}
    (ε : ℝ) (h : Fin 2 → section4C2Graph d R)
    (t : EuclideanSpace ℝ (Fin d)) (z : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (-2 * ε) • gradient (h 1).val t -
    (z + ε) • (gradient (h 0).val t - gradient (h 1).val t)

/-- Pointwise estimate for the frozen coefficient `c`. -/
theorem section4_bounds_cross_term_bound
    {d : ℕ} {R : ℝ} (σ : ℝ≥0)
    (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (h : Fin 2 → section4C2Graph d R)
    (hNorm : ∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hjet : ∀ i, (h i).val 0 = 0 ∧
      HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Metric.ball 0 R)
    {ε z : ℝ} (hz : z ∈ Set.Icc (-ε) ε) :
    ‖section4BoundsCrossTerm ε h t z‖ ≤ 2 * (M 0 + M 1) * ε * ‖t‖ := by
  have hε : 0 ≤ ε := by rcases hz with ⟨hz₁, hz₂⟩; linarith
  have hz₀ : |z + ε| ≤ 2 * ε := by
    rw [abs_le]
    constructor <;> rcases hz with ⟨hz₁, hz₂⟩ <;> linarith
  have hz₁ : |z - ε| ≤ 2 * ε := by
    rw [abs_le]
    constructor <;> rcases hz with ⟨hz₁, hz₂⟩ <;> linarith
  have hD₀ := section4_c2_graph_deriv_norm_bounds σ (h 0) (M 0) (hM 0) (hNorm 0)
    (hjet 0).2 ht
  have hD₁ := section4_c2_graph_deriv_norm_bounds σ (h 1) (M 1) (hM 1) (hNorm 1)
    (hjet 1).2 ht
  have hgrad₀ : ‖gradient (h 0).val t‖ ≤ M 0 * ‖t‖ := by
    rw [← fderiv_norm_eq_gradient_norm]
    exact hD₀.1
  have hgrad₁ : ‖gradient (h 1).val t‖ ≤ M 1 * ‖t‖ := by
    rw [← fderiv_norm_eq_gradient_norm]
    exact hD₁.1
  have hrewrite : section4BoundsCrossTerm ε h t z =
      -(z + ε) • gradient (h 0).val t + (z - ε) • gradient (h 1).val t := by
    dsimp [section4BoundsCrossTerm]
    module
  calc
    _ ≤ ‖-(z + ε) • gradient (h 0).val t‖ +
        ‖(z - ε) • gradient (h 1).val t‖ := by rw [hrewrite]; exact norm_add_le _ _
    _ = |z + ε| * ‖gradient (h 0).val t‖ + |z - ε| * ‖gradient (h 1).val t‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_neg]
    _ ≤ (2 * ε) * (M 0 * ‖t‖) + (2 * ε) * (M 1 * ‖t‖) := by
      apply add_le_add
      · calc
          |z + ε| * ‖gradient (h 0).val t‖ ≤ (2 * ε) * ‖gradient (h 0).val t‖ :=
            mul_le_mul_of_nonneg_right hz₀ (norm_nonneg _)
          _ ≤ (2 * ε) * (M 0 * ‖t‖) :=
            mul_le_mul_of_nonneg_left hgrad₀ (by positivity)
      · calc
          |z - ε| * ‖gradient (h 1).val t‖ ≤ (2 * ε) * ‖gradient (h 1).val t‖ :=
            mul_le_mul_of_nonneg_right hz₁ (norm_nonneg _)
          _ ≤ (2 * ε) * (M 1 * ‖t‖) :=
            mul_le_mul_of_nonneg_left hgrad₁ (by positivity)
    _ = 2 * (M 0 + M 1) * ε * ‖t‖ := by ring

/-- The frozen scale factor `s i t`. -/
noncomputable def section4BoundsScale {d : ℕ} {R : ℝ}
    (h : Fin 2 → section4C2Graph d R) (i : Fin 2)
    (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)

/-- Lower, uniform upper, and quadratic error bounds for the scale factors. -/
theorem section4_bounds_scale_facts
    {d : ℕ} {R : ℝ} (σ : ℝ≥0)
    (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (h : Fin 2 → section4C2Graph d R)
    (hNorm : ∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hjet : ∀ i, (h i).val 0 = 0 ∧
      HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Metric.ball 0 R) (i : Fin 2) :
    1 ≤ section4BoundsScale h i t ∧
    section4BoundsScale h i t ≤ Real.sqrt (1 + M i ^ 2) ∧
    section4BoundsScale h i t - 1 ≤ M i ^ 2 * ‖t‖ ^ 2 / 2 := by
  have hD := section4_c2_graph_deriv_norm_bounds σ (h i) (M i) (hM i) (hNorm i)
    (hjet i).2 ht
  have hMi : 0 ≤ M i := hM i
  let x := ‖fderiv ℝ (h i).val t‖
  have hx : 0 ≤ x := norm_nonneg _
  have hxle : x ≤ M i * ‖t‖ := hD.1
  have hxleSup : x ≤ M i := hD.2
  have hx2 : x ^ 2 ≤ M i ^ 2 * ‖t‖ ^ 2 := by
    rw [pow_two]
    calc
      x * x ≤ (M i * ‖t‖) * x := mul_le_mul_of_nonneg_right hxle hx
      _ ≤ (M i * ‖t‖) * (M i * ‖t‖) :=
        mul_le_mul_of_nonneg_left hxle (by positivity)
      _ = M i ^ 2 * ‖t‖ ^ 2 := by ring_nf
  have hrootone : 1 ≤ Real.sqrt (1 + x ^ 2) := by
    rw [Real.one_le_sqrt]
    nlinarith [sq_nonneg x]
  have hrootupper : Real.sqrt (1 + x ^ 2) ≤ Real.sqrt (1 + M i ^ 2) := by
    have hx2sup : x ^ 2 ≤ M i ^ 2 := by
      rw [pow_two]
      calc
        x * x ≤ M i * x := mul_le_mul_of_nonneg_right hxleSup hx
        _ ≤ M i * M i := mul_le_mul_of_nonneg_left hxleSup hMi
        _ = M i ^ 2 := by ring
    apply Real.sqrt_le_sqrt
    nlinarith
  have hsmall : Real.sqrt (1 + x ^ 2) ≤ 1 + x ^ 2 / 2 := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have hrooterror : Real.sqrt (1 + x ^ 2) - 1 ≤ M i ^ 2 * ‖t‖ ^ 2 / 2 := by
    calc
      Real.sqrt (1 + x ^ 2) - 1 ≤ x ^ 2 / 2 := by linarith
      _ ≤ M i ^ 2 * ‖t‖ ^ 2 / 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · simp [section4BoundsScale]
  · refine ⟨?_, ?_⟩
    · simpa [section4BoundsScale] using hrootupper
    · simpa [section4BoundsScale, x] using hrooterror




end PaperFormalization.Internal

end
