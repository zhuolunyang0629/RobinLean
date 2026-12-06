module

public import PaperFormalization.Internal.Section5UHS3Global
public import PaperFormalization.Internal.Section5GapScales
public import PaperFormalization.Internal.Section3FirstEstimateData
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Coeff
public import PaperFormalization.Internal.WeakGradientCompSmooth
public import PaperFormalization.Internal.WeakGradientBasic
public import PaperFormalization.Frozen.Section3GapSet
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Module.Connected
public import PaperFormalization.Frozen.Section3Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.Cauchy
public import PaperFormalization.Internal.Section3RobinC1Tests
public import PaperFormalization.Internal.Section5UHGapPaths
public import PaperFormalization.Internal.Section5UHHarmonicMax
public import PaperFormalization.Internal.Section3AffineGeometry
public import Mathlib.Topology.ExtendFrom
public import PaperFormalization.Internal.Section5AffineBridgeGreen
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Internal.GapDomainData
public import PaperFormalization.Internal.Section4FibreMeasure
public import PaperFormalization.Internal.Section5UHLocalTrace
public import PaperFormalization.Internal.Section3FaceIntegralC1
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PaperFormalization.Internal.Section5UHGapPathIncrement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Set
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.DefEqTransformations

/-! Section 5 (Lemma 5.5), vertical derivative bound: the boundary-layer profile and two limit lemmas (`δ → 0`, bump averages). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

/-- A continuous function whose bump averages are `O(ρ^θ)` vanishes at the centre. -/
theorem section5_vd_zero_of_bump_bounds {d : ℕ} {t₀ : EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΦ : ContinuousAt Φ t₀) {B θ ρ₀ : ℝ} (hθ : 0 < θ)
    (hρ₀ : 0 < ρ₀)
    (h : ∀ ρ, 0 < ρ → ρ < ρ₀ → ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable φ ∧ Integrable (fun t => φ t * Φ t) ∧ (∀ t, 0 ≤ φ t) ∧
      (∀ t, φ t ≠ 0 → dist t t₀ < ρ) ∧ 0 < ∫ t, φ t ∧
      |∫ t, φ t * Φ t| ≤ B * ρ ^ θ * ∫ t, φ t) :
    Φ t₀ = 0 := by
  by_contra hne
  set η := |Φ t₀| with hη
  have hηpos : 0 < η := abs_pos.mpr hne
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.continuousAt_iff.mp hΦ (η / 4) (by linarith)
  have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), B * ρ ^ θ < η / 4 := by
    have ht : Tendsto (fun ρ : ℝ => B * ρ ^ θ) (𝓝 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le)).tendsto).const_mul B
      simpa [Real.zero_rpow hθ.ne'] using this
    exact nhdsWithin_le_nhds (ht.eventually (gt_mem_nhds (by linarith)))
  have hpos : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ρ < min ρ₀ ρ₁ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (lt_min hρ₀ hρ₁))]
      with ρ h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨ρ, hρB, hρ0, hρlt⟩ := (hsmall.and hpos).exists
  obtain ⟨φ, hφi, hφΦ, hφ0, hφs, hm, hb⟩ := h ρ hρ0 (lt_of_lt_of_le hρlt (min_le_left _ _))
  have hρρ₁ : ρ < ρ₁ := lt_of_lt_of_le hρlt (min_le_right _ _)
  have hi : Integrable (fun t => φ t * (Φ t - Φ t₀)) := by
    refine (hφΦ.sub (hφi.mul_const (Φ t₀))).congr (ae_of_all _ fun t => ?_)
    simp only [Pi.sub_apply]
    ring
  have hfun : (fun t => φ t * (Φ t - Φ t₀)) = fun t => φ t * Φ t - Φ t₀ * φ t := by
    funext t; ring
  have hdiff : ∫ t, φ t * (Φ t - Φ t₀) = (∫ t, φ t * Φ t) - Φ t₀ * ∫ t, φ t := by
    rw [hfun, integral_sub hφΦ (hφi.const_mul _), integral_const_mul]
  have hbound : |∫ t, φ t * (Φ t - Φ t₀)| ≤ η / 4 * ∫ t, φ t := by
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul]
    refine integral_mono hi.abs (hφi.const_mul _) fun t => ?_
    by_cases ht : φ t = 0
    · simp [ht]
    · have := hball (lt_trans (hφs t ht) hρρ₁)
      rw [Real.dist_eq] at this
      simp only
      rw [abs_mul, abs_of_nonneg (hφ0 t)]
      nlinarith [hφ0 t]
  have e3 : Φ t₀ * ∫ t, φ t = (∫ t, φ t * Φ t) - ∫ t, φ t * (Φ t - Φ t₀) := by
    rw [hdiff]; ring
  have e2 : |Φ t₀ * ∫ t, φ t| ≤ |∫ t, φ t * Φ t| + |∫ t, φ t * (Φ t - Φ t₀)| := by
    rw [e3]
    have := abs_add_le (∫ t, φ t * Φ t) (-∫ t, φ t * (Φ t - Φ t₀))
    rwa [abs_neg, ← sub_eq_add_neg] at this
  have e1 : |Φ t₀ * ∫ t, φ t| = η * ∫ t, φ t := by
    rw [abs_mul, abs_of_pos hm]
  have key : η * ∫ t, φ t ≤ (B * ρ ^ θ + η / 4) * ∫ t, φ t := by
    rw [← e1]
    nlinarith
  have : η ≤ B * ρ ^ θ + η / 4 := le_of_mul_le_mul_right key hm
  linarith

/-- Passing to the limit `δ → 0⁺` in a family of bounds. -/
theorem section5_vd_le_of_forall_delta {X H θ b D c₀ δ₀ : ℝ} (hb : 0 < b) (hδ₀ : 0 < δ₀)
    (h : ∀ δ, 0 < δ → δ < δ₀ → X ≤ H * (2 * δ + b) ^ θ * (2 * δ * D + c₀)) :
    X ≤ H * b ^ θ * c₀ := by
  have hc : ContinuousAt (fun δ : ℝ => H * (2 * δ + b) ^ θ * (2 * δ * D + c₀)) 0 := by
    have h0 : ContinuousAt (fun δ : ℝ => 2 * δ + b) 0 := by fun_prop
    have h1 : ContinuousAt (fun δ : ℝ => (2 * δ + b) ^ θ) 0 :=
      h0.rpow_const (Or.inl (by norm_num; exact hb.ne'))
    exact (continuousAt_const.mul h1).mul (by fun_prop)
  have ht : Tendsto (fun δ : ℝ => H * (2 * δ + b) ^ θ * (2 * δ * D + c₀)) (𝓝[>] 0)
      (𝓝 (H * b ^ θ * c₀)) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa using this
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hδ₀)] with δ h1 h2
  exact h δ h1 h2

/-- The boundary-layer profile: `1` on `[-δ, 0]`, `0` below `-2δ` and above `1`. -/
@[expose] noncomputable def section5VdLayer (δ : ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition (s / δ + 2) * Real.smoothTransition (1 - s)

theorem section5VdLayer_contDiff (δ : ℝ) : ContDiff ℝ 1 (section5VdLayer δ) := by
  unfold section5VdLayer
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const δ).add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem section5VdLayer_nonneg (δ s : ℝ) : 0 ≤ section5VdLayer δ s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem section5VdLayer_le_one (δ s : ℝ) : section5VdLayer δ s ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem section5VdLayer_zero {δ : ℝ} (hδ : 0 < δ) : section5VdLayer δ 0 = 1 := by
  unfold section5VdLayer
  rw [Real.smoothTransition.one_of_one_le (by rw [zero_div]; norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num), one_mul]

theorem section5VdLayer_of_le {δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ -2 * δ) : section5VdLayer δ s = 0 := by
  unfold section5VdLayer
  rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
  have : s / δ ≤ -2 := by rw [div_le_iff₀ hδ]; linarith
  linarith

theorem section5VdLayer_of_ge {δ s : ℝ} (hs : 1 ≤ s) : section5VdLayer δ s = 0 := by
  unfold section5VdLayer
  rw [show Real.smoothTransition (1 - s) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),
    mul_zero]

theorem section5VdLayer_deriv_nonneg {δ s : ℝ} (hδ : 0 < δ) (hs : s < 0) : 0 ≤ deriv (section5VdLayer δ) s := by
  have hev : section5VdLayer δ =ᶠ[𝓝 s] fun s => Real.smoothTransition (s / δ + 2) := by
    filter_upwards [Iio_mem_nhds hs] with r hr
    unfold section5VdLayer
    have hr' : r < 0 := hr
    rw [show Real.smoothTransition (1 - r) = 1 from Real.smoothTransition.one_of_one_le (by linarith),
      mul_one]
  rw [hev.deriv_eq]
  have hm : Monotone fun s : ℝ => Real.smoothTransition (s / δ + 2) :=
    Real.smoothTransition.monotone.comp fun x y hxy => by
      have : x / δ ≤ y / δ := div_le_div_of_nonneg_right hxy hδ.le
      linarith
  exact hm.deriv_nonneg

theorem section5VdLayer_deriv_of_lt {δ s : ℝ} (hδ : 0 < δ) (hs : s < -2 * δ) : deriv (section5VdLayer δ) s = 0 := by
  have hev : section5VdLayer δ =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hs] with r hr
    exact section5VdLayer_of_le hδ (le_of_lt hr)
  rw [hev.deriv_eq, deriv_const]

/-- A primitive of the layer profile. -/
@[expose] noncomputable def section5VdLayerInt (δ : ℝ) (s : ℝ) : ℝ := ∫ r in (-2 * δ)..s, section5VdLayer δ r

theorem section5VdLayerInt_hasDerivAt (δ s : ℝ) : HasDerivAt (section5VdLayerInt δ) (section5VdLayer δ s) s :=
  ((section5VdLayer_contDiff δ).continuous.integral_hasStrictDerivAt (-2 * δ) s).hasDerivAt

theorem section5VdLayerInt_contDiff (δ : ℝ) : ContDiff ℝ 1 (section5VdLayerInt δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (section5VdLayerInt_hasDerivAt δ s).differentiableAt, ?_⟩
  have : deriv (section5VdLayerInt δ) = section5VdLayer δ := funext fun s => (section5VdLayerInt_hasDerivAt δ s).deriv
  rw [this]
  exact (section5VdLayer_contDiff δ).continuous

theorem section5VdLayerInt_of_le {δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ -2 * δ) : section5VdLayerInt δ s = 0 := by
  unfold section5VdLayerInt
  rw [intervalIntegral.integral_symm, neg_eq_zero]
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => ?_).trans (by simp)
  rw [Set.uIcc_of_le hs] at hr
  exact section5VdLayer_of_le hδ hr.2

theorem section5VdLayerInt_zero_le {δ : ℝ} (hδ : 0 < δ) : section5VdLayerInt δ 0 ≤ 2 * δ := by
  unfold section5VdLayerInt
  have h1 : ∫ r in (-2 * δ)..0, section5VdLayer δ r ≤ ∫ r in (-2 * δ)..0, (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith)
      ((section5VdLayer_contDiff δ).continuous.intervalIntegrable _ _) intervalIntegrable_const
      fun r _ => section5VdLayer_le_one δ r
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
  linarith

end PaperFormalization.Internal
