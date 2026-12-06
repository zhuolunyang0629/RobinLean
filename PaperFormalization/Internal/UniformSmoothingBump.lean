module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import PaperFormalization.Internal.H1SmoothSequence
public import PaperFormalization.Internal.WeakGradientBasic
public import PaperFormalization.Internal.L2TranslationRepresentative
public import PaperFormalization.Internal.LpWeightedTranslation
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import PaperFormalization.Internal.SmoothH1
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Convolution
public import PaperFormalization.Internal.UniformSmoothingTranslation

/-!
# Uniform L² error for normalized compactly supported bump averages.
-/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ContDiff NNReal ENNReal Convolution

namespace PaperFormalization.Internal

theorem uniform_smoothing_normalized_bump_error_bound_aux
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfg : PaperFormalization.Sobolev.has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) f g)
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    (eLpNorm (fun x ↦ (∫ y, b.normed volume y * f (x - y) ∂volume) - f x)
      2 volume).toReal ≤ b.rOut * (eLpNorm g 2 volume).toReal := by
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ b.normed volume y
  let u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hf.toLp f
  let τ : EuclideanSpace ℝ (Fin d) → Lp ℝ 2 volume :=
    fun y ↦ Lp.compMeasurePreserving (fun x ↦ x - y)
      (measurePreserving_sub_right volume y) u
  let A : Lp ℝ 2 volume := ∫ y, ρ y • (τ y - u) ∂volume
  have hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] f := hf.coeFn_toLp
  have hρcont : Continuous ρ := b.continuous_normed
  have hρsupport : HasCompactSupport ρ := b.hasCompactSupport_normed
  have hρlp : MemLp ρ 2 volume := hρcont.memLp_of_hasCompactSupport hρsupport
  have hρint : Integrable ρ volume := hρcont.integrable_of_hasCompactSupport hρsupport
  have hmass : ∫ y, ρ y ∂volume = 1 := b.integral_normed
  have hweighted :=
    integrable_smul_l2_translate_sub_and_norm_integral_le u hρcont hρsupport
  have hrep := coeFn_integral_smul_l2_translate_sub_ae_eq_integral
    u hρcont hρsupport
  have hτrep (y : EuclideanSpace ℝ (Fin d)) :
      (τ y : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        (fun x ↦ f (x - y)) := by
    change Lp.compMeasurePreserving (fun x ↦ x - y)
      (measurePreserving_sub_right volume y) (hf.toLp f) =ᵐ[volume] _
    rw [Lp.toLp_compMeasurePreserving]
    exact (hf.comp_measurePreserving (measurePreserving_sub_right volume y)).coeFn_toLp
  have htranslate (y : EuclideanSpace ℝ (Fin d)) :
      ‖τ y - u‖ ≤ ‖y‖ * (eLpNorm g 2 volume).toReal := by
    rw [← dist_eq_norm, Lp.dist_def]
    calc
      (eLpNorm (fun x ↦ (τ y) x - u x) 2 volume).toReal =
          (eLpNorm (fun x ↦ f (x - y) - f x) 2 volume).toReal := by
            exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((hτrep y).sub hu))
      _ ≤ ‖-y‖ * (eLpNorm g 2 volume).toReal := by
        simpa only [sub_eq_add_neg] using
          uniform_smoothing_translation_bound_aux f g hf hg hfg (-y)
      _ = ‖y‖ * (eLpNorm g 2 volume).toReal := by rw [norm_neg]
  have hkernel_bound (y : EuclideanSpace ℝ (Fin d)) :
      |ρ y| * ‖τ y - u‖ ≤
        (b.rOut * (eLpNorm g 2 volume).toReal) * ρ y := by
    have hρnonneg : 0 ≤ ρ y := b.nonneg_normed y
    by_cases hρzero : ρ y = 0
    · simp [hρzero]
    · have hball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) b.rOut := by
        rw [← b.support_normed_eq (μ := volume)]
        exact hρzero
      have hy : ‖y‖ ≤ b.rOut := by
        have hy' : dist y 0 < b.rOut := Metric.mem_ball.mp hball
        simpa only [dist_zero_right] using hy'.le
      calc
        |ρ y| * ‖τ y - u‖ = ρ y * ‖τ y - u‖ := by
          rw [abs_of_nonneg hρnonneg]
        _ ≤ ρ y * (‖y‖ * (eLpNorm g 2 volume).toReal) :=
          mul_le_mul_of_nonneg_left (htranslate y) hρnonneg
        _ ≤ ρ y * (b.rOut * (eLpNorm g 2 volume).toReal) := by
          gcongr
        _ = (b.rOut * (eLpNorm g 2 volume).toReal) * ρ y := by ring
  have hmajorant : Integrable
      (fun y ↦ (b.rOut * (eLpNorm g 2 volume).toReal) * ρ y) volume :=
    hρint.const_mul _
  have hweighted_bound :
      ∫ y, |ρ y| * ‖τ y - u‖ ∂volume ≤ b.rOut * (eLpNorm g 2 volume).toReal := by
    calc
      _ ≤ ∫ y, (b.rOut * (eLpNorm g 2 volume).toReal) * ρ y ∂volume :=
        integral_mono_ae hweighted.2.1 hmajorant (Filter.Eventually.of_forall hkernel_bound)
      _ = (b.rOut * (eLpNorm g 2 volume).toReal) * ∫ y, ρ y ∂volume := by
        rw [integral_const_mul]
      _ = b.rOut * (eLpNorm g 2 volume).toReal := by
        rw [b.integral_normed, mul_one]
  have hAnorm : ‖A‖ ≤ b.rOut * (eLpNorm g 2 volume).toReal := by
    change ‖∫ y, ρ y • (τ y - u) ∂volume‖ ≤ _
    exact hweighted.2.2.trans hweighted_bound
  let error : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (∫ y, ρ y * f (x - y) ∂volume) - f x
  have herror_rep : (A : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] error := by
    filter_upwards [hrep, hu] with x hAx hx
    have hmap : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ x - y)
        volume volume := volume.measurePreserving_sub_left x
    have hcomp : (Lp.compMeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ x - y)
        hmap u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
          (fun y ↦ f (x - y)) := by
      change Lp.compMeasurePreserving (fun y ↦ x - y) hmap (hf.toLp f) =ᵐ[volume] _
      rw [Lp.toLp_compMeasurePreserving]
      exact (hf.comp_measurePreserving hmap).coeFn_toLp
    have hcomp' : (fun y ↦ u (x - y)) =ᵐ[volume] fun y ↦ f (x - y) := by
      exact (Lp.coeFn_compMeasurePreserving u hmap).symm.trans hcomp
    have hconv : ∫ y, ρ y * u (x - y) ∂volume =
        ∫ y, ρ y * f (x - y) ∂volume := by
      apply integral_congr_ae
      filter_upwards [hcomp'] with y hy
      rw [hy]
    have huconst : Integrable (fun y ↦ ρ y * u x) volume := hρint.mul_const (u x)
    have hρu_shift : Integrable (fun y ↦ ρ y * u (x - y)) volume := by
      have hm : MemLp (fun y ↦ u (x - y)) 2 volume :=
        (Lp.memLp u).comp_measurePreserving hmap
      exact hρlp.integrable_mul hm
    have hclass_integral :
        (∫ y, ρ y * (u (x - y) - u x) ∂volume) =
          (∫ y, ρ y * u (x - y) ∂volume) - u x := by
      have hfun : (fun y ↦ ρ y * (u (x - y) - u x)) =
          (fun y ↦ ρ y * u (x - y) - ρ y * u x) := by
        funext y
        ring
      rw [hfun, integral_sub hρu_shift huconst]
      simp only [integral_mul_const, hmass, one_mul]
    calc
      A x = ∫ y, ρ y * (u (x - y) - u x) ∂volume := by
        simpa only [smul_eq_mul] using hAx
      _ = (∫ y, ρ y * u (x - y) ∂volume) - u x := hclass_integral
      _ = (∫ y, ρ y * f (x - y) ∂volume) - f x := by rw [hconv, hx]
      _ = error x := rfl
  have hnorm_eq : ‖A‖ = (eLpNorm error 2 volume).toReal := by
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae herror_rep)
  change (eLpNorm error 2 volume).toReal ≤ _
  rw [← hnorm_eq]
  exact hAnorm

end PaperFormalization.Internal

end
