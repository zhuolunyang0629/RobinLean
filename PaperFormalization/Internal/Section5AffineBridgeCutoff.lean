module

public import PaperFormalization.Internal.Section5AffineBridgeStep
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# The cutoff argument: a vanishing-at-the-wall derivative integrates to zero

If `F` is differentiable on a ball with `|F| ≤ C(R² − |t|²)` and bounded derivative, then `∫_B ∂_b F = 0`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal Interval

namespace PaperFormalization.Internal

section Cutoff

theorem section5AffineBridge_cutoff_integral_zero {d : ℕ} {R : ℝ} (hR : 0 < R)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (b : EuclideanSpace ℝ (Fin d)) (C₁ C₂ : ℝ)
    (hdiff : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R, DifferentiableAt ℝ F t)
    (hder : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R, |fderiv ℝ F t b| ≤ C₁)
    (hwall : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R, |F t| ≤ C₂ * (R ^ 2 - ‖t‖ ^ 2)) :
    ∫ t in ball (0 : EuclideanSpace ℝ (Fin d)) R, fderiv ℝ F t b = 0 := by
  classical
  set B : Set (EuclideanSpace ℝ (Fin d)) := ball 0 R with hB
  have hBm : MeasurableSet B := measurableSet_ball
  obtain ⟨Cθ, hCθ0, hCθ⟩ := section5AffineBridge_step_deriv_bound
  have hFcont : ContinuousOn F B := fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
  have hC₂ : 0 ≤ C₂ := by
    have := hwall 0 (mem_ball_self hR)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at this
    by_contra hneg
    rw [not_le] at hneg
    nlinarith [abs_nonneg (F 0), pow_pos hR 2]
  let κ : ℕ → ℝ := fun k => (k : ℝ) + 1
  have hκ : ∀ k, 1 ≤ κ k := fun k => by simp only [κ]; linarith [Nat.cast_nonneg (α := ℝ) k]
  let u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k x => κ k * (R ^ 2 - ‖x‖ ^ 2) - 1
  let ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k x => Real.smoothTransition (u k x)
  have hu_c : ∀ k, ContDiff ℝ ∞ (u k) := fun k => by
    simp only [u]
    exact (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))).sub contDiff_const
  have hρ_c : ∀ k, ContDiff ℝ ∞ (ρ k) := fun k => Real.smoothTransition.contDiff.comp (hu_c k)
  have hρd : ∀ k x, fderiv ℝ (ρ k) x b =
      deriv Real.smoothTransition (u k x) * (-(κ k) * (2 * inner ℝ x b)) := by
    intro k x
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have h2 : HasFDerivAt (u k) (κ k • (-((2 : ℕ) • innerSL ℝ x))) x :=
      ((h1.const_sub (R ^ 2)).const_mul (κ k)).sub_const 1
    have h3 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (u k x)).hasDerivAt.comp_hasFDerivAt
      x h2
    have h4 : fderiv ℝ (ρ k) x = deriv Real.smoothTransition (u k x) •
        (κ k • (-((2 : ℕ) • innerSL ℝ x))) := h3.fderiv
    rw [h4]
    simp [innerSL_apply_apply]
  have hev : ∀ x ∈ B, ∀ᶠ k in atTop, 1 < u k x := by
    intro x hx
    have hc : 0 < R ^ 2 - ‖x‖ ^ 2 := by
      have : ‖x‖ < R := mem_ball_zero_iff.mp hx
      nlinarith [norm_nonneg x]
    obtain ⟨N, hN⟩ := exists_nat_ge (3 / (R ^ 2 - ‖x‖ ^ 2))
    filter_upwards [eventually_ge_atTop N] with k hk
    have h1 : (N : ℝ) ≤ κ k := by
      simp only [κ]; have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h2 : 3 ≤ κ k * (R ^ 2 - ‖x‖ ^ 2) := by
      have := (div_le_iff₀ hc).mp (hN.trans h1)
      linarith
    simp only [u]; linarith
  have hsupp : ∀ k, tsupport (ρ k) ⊆ {x | ‖x‖ ^ 2 ≤ R ^ 2 - 1 / κ k} := by
    intro k
    apply closure_minimal
    · intro x hx
      have hne : Real.smoothTransition (u k x) ≠ 0 := hx
      have hpos : 0 < u k x := by
        by_contra h
        exact hne (Real.smoothTransition.zero_of_nonpos (not_lt.mp h))
      have hk : 0 < κ k := lt_of_lt_of_le one_pos (hκ k)
      show ‖x‖ ^ 2 ≤ R ^ 2 - 1 / κ k
      have h1 : 1 < κ k * (R ^ 2 - ‖x‖ ^ 2) := by simp only [u] at hpos; linarith
      have h2 : 1 / κ k ≤ R ^ 2 - ‖x‖ ^ 2 := by
        rw [div_le_iff₀ hk]; linarith
      linarith
    · exact isClosed_le (continuous_norm.pow 2) continuous_const
  let K : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k => {x | ‖x‖ ^ 2 ≤ R ^ 2 - 1 / κ k}
  have hKB : ∀ k, K k ⊆ B := by
    intro k x hx
    have hk : 0 < κ k := lt_of_lt_of_le one_pos (hκ k)
    have : ‖x‖ ^ 2 < R ^ 2 := by
      have := one_div_pos.mpr hk
      have hx' : ‖x‖ ^ 2 ≤ R ^ 2 - 1 / κ k := hx
      linarith
    have : ‖x‖ < R := by nlinarith [norm_nonneg x]
    exact mem_ball_zero_iff.mpr this
  have hKc : ∀ k, IsCompact (K k) := fun k =>
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).of_isClosed_subset
      (isClosed_le (continuous_norm.pow 2) continuous_const)
      (fun x hx => mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp (hKB k hx)).le)
  have hρ01 : ∀ k x, |ρ k x| ≤ 1 := fun k x => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  -- zero outside the compact sets
  have hρ0 : ∀ k x, x ∉ K k → ρ k x = 0 := fun k x hx =>
    Function.notMem_support.mp fun h => hx (hsupp k (subset_tsupport _ h))
  have hdρ0 : ∀ k x, x ∉ K k → fderiv ℝ (ρ k) x = 0 := fun k x hx =>
    Function.notMem_support.mp fun h => hx (hsupp k (support_fderiv_subset ℝ h))
  -- integrability
  have hI1 : ∀ k, Integrable (fun x => fderiv ℝ F x b * ρ k x) := fun k => by
    rw [← integrableOn_iff_integrable_of_support_subset (s := K k)]
    · refine Measure.integrableOn_of_bounded (M := C₁) (hKc k).measure_lt_top.ne ?_ ?_
      · exact ((measurable_fderiv_apply_const ℝ F b).mul
          (hρ_c k).continuous.measurable).aestronglyMeasurable
      · refine (ae_restrict_iff' (hKc k).measurableSet).mpr (Eventually.of_forall fun x hx => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have := hder x (hKB k hx)
        have h2 := hρ01 k x
        calc |fderiv ℝ F x b| * |ρ k x| ≤ C₁ * 1 :=
          mul_le_mul this h2 (abs_nonneg _) ((abs_nonneg _).trans this)
          _ = C₁ := mul_one _
    · intro x hx
      by_contra hxK
      exact hx (by simp [hρ0 k x hxK])
  have hI2 : ∀ k, Integrable (fun x => F x * fderiv ℝ (ρ k) x b) := fun k => by
    rw [← integrableOn_iff_integrable_of_support_subset (s := K k)]
    · refine ContinuousOn.integrableOn_compact (hKc k) ?_
      exact (hFcont.mono (hKB k)).mul
        (((hρ_c k).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
    · intro x hx
      by_contra hxK
      exact hx (by simp [hdρ0 k x hxK])
  have hI3 : ∀ k, Integrable (fun x => F x * ρ k x) := fun k => by
    rw [← integrableOn_iff_integrable_of_support_subset (s := K k)]
    · exact ContinuousOn.integrableOn_compact (hKc k)
        ((hFcont.mono (hKB k)).mul (hρ_c k).continuous.continuousOn)
    · intro x hx
      by_contra hxK
      exact hx (by simp [hρ0 k x hxK])
  have hparts : ∀ k, ∫ x, F x * fderiv ℝ (ρ k) x b = -∫ x, fderiv ℝ F x b * ρ k x := fun k =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hI1 k) (hI2 k) (hI3 k)
      (fun x hx => hdiff x (hKB k (by
        have := hsupp k hx; exact this)))
      (fun x _ => ((hρ_c k).differentiable (by simp)) x)
  have hset1 : ∀ k, ∫ x, F x * fderiv ℝ (ρ k) x b = ∫ x in B, F x * fderiv ℝ (ρ k) x b :=
    fun k => (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have : x ∉ K k := fun h => hx (hKB k h)
      simp [hdρ0 k x this]).symm
  have hset2 : ∀ k, ∫ x, fderiv ℝ F x b * ρ k x = ∫ x in B, fderiv ℝ F x b * ρ k x :=
    fun k => (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have : x ∉ K k := fun h => hx (hKB k h)
      simp [hρ0 k x this]).symm
  have hfinB : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) B volume :=
    integrableOn_const (measure_ball_lt_top).ne
  let B1 : ℝ := 4 * C₂ * Cθ * R * ‖b‖
  have hB1 : 0 ≤ B1 := by
    have := norm_nonneg b
    positivity
  have hlim1 : Tendsto (fun k => ∫ x in B, F x * fderiv ℝ (ρ k) x b) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict B)
      (F := fun k x => F x * fderiv ℝ (ρ k) x b) (f := fun _ => (0 : ℝ)) (fun _ => B1)
      (fun k => (hFcont.mul (((hρ_c k).continuous_fderiv (by simp)).clm_apply
        continuous_const).continuousOn).aestronglyMeasurable hBm)
      (by simpa using (hfinB.const_mul B1))
      (fun k => (ae_restrict_iff' hBm).mpr (Eventually.of_forall fun x hx => ?_))
      ((ae_restrict_iff' hBm).mpr (Eventually.of_forall fun x hx => ?_))
    · simpa using h
    · rw [hρd k x, Real.norm_eq_abs]
      by_cases hz : u k x < 0 ∨ 1 < u k x
      · rw [(hCθ (u k x)).2 hz]; simpa using hB1
      · push_neg at hz
        have hκk : 0 < κ k := lt_of_lt_of_le one_pos (hκ k)
        have hc : 0 ≤ R ^ 2 - ‖x‖ ^ 2 := by
          have : ‖x‖ < R := mem_ball_zero_iff.mp hx
          nlinarith [norm_nonneg x]
        have hF := hwall x hx
        have hθ := (hCθ (u k x)).1
        have hin : |inner ℝ x b| ≤ R * ‖b‖ :=
          (abs_real_inner_le_norm x b).trans
            (mul_le_mul_of_nonneg_right (le_of_lt (mem_ball_zero_iff.mp hx)) (norm_nonneg b))
        have hk2 : κ k * (R ^ 2 - ‖x‖ ^ 2) ≤ 2 := by
          have := hz.2; simp only [u] at this; linarith
        have hRb : 0 ≤ R * ‖b‖ := by positivity
        have e1 : |F x * (deriv Real.smoothTransition (u k x) * (-κ k * (2 * inner ℝ x b)))| =
            |F x| * (|deriv Real.smoothTransition (u k x)| * (κ k * (2 * |inner ℝ x b|))) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hκk]
          norm_num
        rw [e1]
        calc |F x| * (|deriv Real.smoothTransition (u k x)| * (κ k * (2 * |inner ℝ x b|)))
            ≤ (C₂ * (R ^ 2 - ‖x‖ ^ 2)) * (Cθ * (κ k * (2 * (R * ‖b‖)))) := by
              gcongr
          _ = (C₂ * Cθ * (R * ‖b‖) * 2) * (κ k * (R ^ 2 - ‖x‖ ^ 2)) := by ring
          _ ≤ (C₂ * Cθ * (R * ‖b‖) * 2) * 2 := by
              gcongr
          _ = B1 := by simp only [B1]; ring
    · refine (Tendsto.congr' ?_ tendsto_const_nhds)
      filter_upwards [hev x hx] with k hk
      rw [hρd k x, (hCθ (u k x)).2 (Or.inr hk)]; simp
  have hlim2 : Tendsto (fun k => ∫ x in B, fderiv ℝ F x b * ρ k x) atTop
      (𝓝 (∫ x in B, fderiv ℝ F x b)) := by
    refine tendsto_integral_of_dominated_convergence (μ := volume.restrict B)
      (F := fun k x => fderiv ℝ F x b * ρ k x) (f := fun x => fderiv ℝ F x b) (fun _ => C₁)
      (fun k => ((measurable_fderiv_apply_const ℝ F b).mul
        (hρ_c k).continuous.measurable).aestronglyMeasurable)
      (by simpa using (hfinB.const_mul C₁))
      (fun k => (ae_restrict_iff' hBm).mpr (Eventually.of_forall fun x hx => ?_))
      ((ae_restrict_iff' hBm).mpr (Eventually.of_forall fun x hx => ?_))
    · rw [Real.norm_eq_abs, abs_mul]
      have := hder x hx
      calc |fderiv ℝ F x b| * |ρ k x| ≤ C₁ * 1 :=
          mul_le_mul this (hρ01 k x) (abs_nonneg _) ((abs_nonneg _).trans this)
        _ = C₁ := mul_one _
    · refine (Tendsto.congr' ?_ tendsto_const_nhds)
      filter_upwards [hev x hx] with k hk
      have : ρ k x = 1 := Real.smoothTransition.one_of_one_le hk.le
      simp [this]
  have h3 : Tendsto (fun k => ∫ x in B, F x * fderiv ℝ (ρ k) x b) atTop
      (𝓝 (-∫ x in B, fderiv ℝ F x b)) := by
    refine hlim2.neg.congr fun k => ?_
    rw [← hset1 k, hparts k, hset2 k]
  have := tendsto_nhds_unique hlim1 h3
  linarith

end Cutoff

end PaperFormalization.Internal
