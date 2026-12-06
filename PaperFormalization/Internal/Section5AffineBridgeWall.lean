module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Vanishing at the wall gives linear decay

A `C¹` function vanishing on `{|t| = R}` is bounded by `C(R² − |t|²)` inside.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal Interval

namespace PaperFormalization.Internal

section Green

open scoped Topology

/-- Uniform Lipschitz bound of a `C¹` function in the horizontal variable gives vanishing at the wall. -/
theorem section5AffineBridge_wall_bound {d : ℕ} {R M : ℝ} (hR : 0 < R)
    {P : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hP : ContDiff ℝ 1 P)
    (hwall : ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ = R → ∀ s, P (t, s) = 0) :
    ∃ C₂ : ℝ, ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R, ∀ s : ℝ, |s| ≤ M →
      |P (t, s)| ≤ C₂ * (R ^ 2 - ‖t‖ ^ 2) := by
  have hPd : Differentiable ℝ P := hP.differentiable one_ne_zero
  have hDc : Continuous (fderiv ℝ P) := hP.continuous_fderiv one_ne_zero
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Icc (-M) M) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hDc.continuousOn
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hP.continuous.continuousOn
  refine ⟨max L 0 * (1 / R) + max C₀ 0 * (4 / (3 * R ^ 2)), fun t ht s hs => ?_⟩
  have htR : ‖t‖ < R := by simpa using ht
  have hc : 0 < R ^ 2 - ‖t‖ ^ 2 := by nlinarith [norm_nonneg t]
  have hsI : s ∈ Icc (-M) M := abs_le.mp hs
  have hmem : ∀ τ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, (τ, s) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Icc (-M) M := fun τ hτ => ⟨hτ, hsI⟩
  by_cases hbig : R / 2 ≤ ‖t‖
  · have ht0 : t ≠ 0 := by
      intro h; rw [h, norm_zero] at hbig; linarith
    set t' : EuclideanSpace ℝ (Fin d) := (R / ‖t‖) • t with ht'
    have hnt : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    have ht'n : ‖t'‖ = R := by
      rw [ht', norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hnt)]
      field_simp
    have hP0 : P (t', s) = 0 := hwall t' ht'n s
    have hdist : ‖t - t'‖ = R - ‖t‖ := by
      have : t - t' = (1 - R / ‖t‖) • t := by rw [ht', sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonpos]
      · field_simp; ring
      · rw [sub_nonpos, one_le_div hnt]; exact htR.le
    have hconv : Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := convex_closedBall _ _
    have hg : ∀ τ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        DifferentiableAt ℝ (fun τ => P (τ, s)) τ := fun τ _ =>
      (hPd (τ, s)).comp τ (differentiableAt_id.prodMk (differentiableAt_const s))
    have hgd : ∀ τ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖fderiv ℝ (fun τ => P (τ, s)) τ‖ ≤ max L 0 := by
      intro τ hτ
      have h1 : fderiv ℝ (fun τ => P (τ, s)) τ =
          (fderiv ℝ P (τ, s)).comp ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] ℝ)) := by
        have hpair : HasFDerivAt (fun τ' : EuclideanSpace ℝ (Fin d) => (τ', s))
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod
              (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) τ :=
          (hasFDerivAt_id τ).prodMk (hasFDerivAt_const s τ)
        exact ((hPd (τ, s)).hasFDerivAt.comp τ hpair).fderiv
      rw [h1]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h2 : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod
          (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ ≤ 1 := by
        rw [ContinuousLinearMap.opNorm_prod]
        simp [Prod.norm_def, ContinuousLinearMap.norm_id_le]
      calc _ ≤ ‖fderiv ℝ P (τ, s)‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ ≤ max L 0 := by rw [mul_one]; exact (hL _ (hmem τ hτ)).trans (le_max_left _ _)
    have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le hg hgd
      (x := t') (y := t) (by simp [ht'n]) (by simpa using htR.le)
    rw [hP0, sub_zero, hdist] at hmv
    have e1 : R - ‖t‖ ≤ (1 / R) * (R ^ 2 - ‖t‖ ^ 2) := by
      have : (1 / R) * (R ^ 2 - ‖t‖ ^ 2) = (R - ‖t‖) * (1 + ‖t‖ / R) := by field_simp; ring
      rw [this]
      have : 0 ≤ (R - ‖t‖) * (‖t‖ / R) := mul_nonneg (by linarith) (by positivity)
      nlinarith
    calc |P (t, s)| = ‖P (t, s)‖ := (Real.norm_eq_abs _).symm
      _ ≤ max L 0 * (R - ‖t‖) := hmv
      _ ≤ max L 0 * ((1 / R) * (R ^ 2 - ‖t‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left e1 (le_max_right _ _)
      _ ≤ (max L 0 * (1 / R) + max C₀ 0 * (4 / (3 * R ^ 2))) * (R ^ 2 - ‖t‖ ^ 2) := by
        have : 0 ≤ max C₀ 0 * (4 / (3 * R ^ 2)) * (R ^ 2 - ‖t‖ ^ 2) := by positivity
        nlinarith
  · have hbig := not_le.mp hbig
    have hb : |P (t, s)| ≤ max C₀ 0 := by
      have := hC₀ (t, s) (hmem t (by simpa using htR.le))
      exact (by simpa [Real.norm_eq_abs] using this : |P (t, s)| ≤ C₀).trans (le_max_left _ _)
    have h34 : 3 * R ^ 2 / 4 ≤ R ^ 2 - ‖t‖ ^ 2 := by nlinarith [norm_nonneg t]
    calc |P (t, s)| ≤ max C₀ 0 := hb
      _ = max C₀ 0 * (4 / (3 * R ^ 2)) * (3 * R ^ 2 / 4) := by field_simp
      _ ≤ max C₀ 0 * (4 / (3 * R ^ 2)) * (R ^ 2 - ‖t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h34 (by positivity)
      _ ≤ (max L 0 * (1 / R) + max C₀ 0 * (4 / (3 * R ^ 2))) * (R ^ 2 - ‖t‖ ^ 2) := by
        have : 0 ≤ max L 0 * (1 / R) * (R ^ 2 - ‖t‖ ^ 2) := by positivity
        nlinarith

end Green

end PaperFormalization.Internal
