module

public import Mathlib.MeasureTheory.Measure.Haar.Unique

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
# Pointwise and Lipschitz bounds for smooth compact-kernel convolution.
-/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ContDiff NNReal ENNReal Convolution

namespace PaperFormalization.Internal

theorem uniform_smoothing_integral_product_l2_bound
    {d : ℕ} (k f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hk : MemLp k 2 volume) (hf : MemLp f 2 volume) :
    |∫ y, k y * f y ∂volume| ≤
      (eLpNorm k 2 volume).toReal * (eLpNorm f 2 volume).toReal := by
  have hholder := integral_mul_norm_le_Lp_mul_Lq (E := ℝ)
    (μ := volume) (f := k) (g := f) Real.HolderConjugate.two_two
    (by simpa using hk) (by simpa using hf)
  have hprod : ∫ y, |k y| * |f y| ∂volume =
      ∫ y, ‖k y‖ * ‖f y‖ ∂volume := by
    apply integral_congr_ae
    filter_upwards with y
    simp only [Real.norm_eq_abs]
  calc
    |∫ y, k y * f y ∂volume| ≤ ∫ y, |k y| * |f y| ∂volume := by
      simpa only [abs_mul] using
        (abs_integral_le_integral_abs (f := fun y ↦ k y * f y))
    _ = ∫ y, ‖k y‖ * ‖f y‖ ∂volume := hprod
    _ ≤ (eLpNorm k 2 volume).toReal * (eLpNorm f 2 volume).toReal := by
      rw [uniform_smoothing_eLpNorm_eq_sqrt_integral_sq k hk,
        uniform_smoothing_eLpNorm_eq_sqrt_integral_sq f hf]
      simpa only [Real.sqrt_eq_rpow, Real.rpow_two, one_div] using hholder

theorem uniform_smoothing_convolution_pointwise_l2_bound_aux
    {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : MemLp f 2 volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    |∫ y, ρ (x - y) * f y ∂volume| ≤
      (eLpNorm ρ 2 volume).toReal * (eLpNorm f 2 volume).toReal := by
  let k : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ρ (x - y)
  have hkcont : Continuous k := by
    exact hρ.continuous.comp (continuous_const.sub continuous_id)
  have hksupp : HasCompactSupport k :=
    hcρ.comp_homeomorph (Homeomorph.subLeft x)
  have hk : MemLp k 2 volume := hkcont.memLp_of_hasCompactSupport hksupp
  have hknorm : eLpNorm k 2 volume = eLpNorm ρ 2 volume :=
    eLpNorm_comp_measurePreserving hρ.continuous.aestronglyMeasurable
      (volume.measurePreserving_sub_left x)
  calc
    |∫ y, ρ (x - y) * f y ∂volume| ≤
        (eLpNorm k 2 volume).toReal * (eLpNorm f 2 volume).toReal := by
      simpa only [k] using uniform_smoothing_integral_product_l2_bound k f hk hf
    _ = (eLpNorm ρ 2 volume).toReal * (eLpNorm f 2 volume).toReal := by rw [hknorm]

theorem uniform_smoothing_convolution_regular_lipschitz_aux
    {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ) :
    ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, MemLp f 2 volume →
      let S : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun x ↦ ∫ y, ρ (x - y) * f y ∂volume
      ContDiff ℝ ∞ S ∧
      (∀ x, |S x| ≤ (C : ℝ) * (eLpNorm f 2 volume).toReal) ∧
      LipschitzWith (C * (eLpNorm f 2 volume).toNNReal) S := by
  have hρlp : MemLp ρ 2 volume := hρ.continuous.memLp_of_hasCompactSupport hcρ
  have hgradcont : Continuous (gradient ρ) := by
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hρ.continuous_fderiv (by simp))
  have hgradcompact : HasCompactSupport (gradient ρ) := by
    exact (hcρ.fderiv ℝ).comp_left
      (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)
  have hgradlp : MemLp (gradient ρ) 2 volume :=
    hgradcont.memLp_of_hasCompactSupport hgradcompact
  have hρweak := has_weak_gradient_on_gradient_of_contDiff
    (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hρ.of_le (by simp))
  let Nρ : ℝ := (eLpNorm ρ 2 volume).toReal
  let Ng : ℝ := (eLpNorm (gradient ρ) 2 volume).toReal
  let C : ℝ≥0 := ⟨max Nρ Ng, le_max_of_le_left (ENNReal.toReal_nonneg)⟩
  have hCρ : Nρ ≤ (C : ℝ) := le_max_left _ _
  have hCg : Ng ≤ (C : ℝ) := le_max_right _ _
  refine ⟨C, ?_⟩
  intro f hf
  let S : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ y, ρ (x - y) * f y ∂volume
  change ContDiff ℝ ∞ S ∧
    (∀ x, |S x| ≤ (C : ℝ) * (eLpNorm f 2 volume).toReal) ∧
    LipschitzWith (C * (eLpNorm f 2 volume).toNNReal) S
  have hSconv (x : EuclideanSpace ℝ (Fin d)) :
      S x = (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x := by
    exact (convolution_mul_swap (x := x)).symm
  have hScont : ContDiff ℝ ∞ S := by
    change ContDiff ℝ ∞ (fun x ↦ ∫ y, ρ (x - y) * f y ∂volume)
    rw [show (fun x ↦ ∫ y, ρ (x - y) * f y ∂volume) =
      (fun x ↦ (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x) from funext hSconv]
    exact hcρ.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hρ (hf.locallyIntegrable (by norm_num))
  have hsup (x : EuclideanSpace ℝ (Fin d)) : |S x| ≤ Nρ * (eLpNorm f 2 volume).toReal := by
    simpa only [S, Nρ] using
      uniform_smoothing_convolution_pointwise_l2_bound_aux ρ hρ hcρ f hf x
  have hsup' (x : EuclideanSpace ℝ (Fin d)) :
      |S x| ≤ (C : ℝ) * (eLpNorm f 2 volume).toReal := by
    exact hsup x |>.trans (mul_le_mul_of_nonneg_right hCρ (ENNReal.toReal_nonneg))
  have hLipschitz : LipschitzWith (C * (eLpNorm f 2 volume).toNNReal) S := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    let η : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ρ (x - y) - ρ (z - y)
    let δ : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ ρ (t + (x - z)) - ρ t
    have hηmem : MemLp η 2 volume := by
      change MemLp (fun y ↦ ρ (x - y) - ρ (z - y)) 2 volume
      exact (hρlp.comp_measurePreserving (volume.measurePreserving_sub_left x)).sub
        (hρlp.comp_measurePreserving (volume.measurePreserving_sub_left z))
    have hδmem : MemLp δ 2 volume := by
      change MemLp (fun t ↦ ρ (t + (x - z)) - ρ t) 2 volume
      exact (hρlp.comp_measurePreserving (measurePreserving_add_right volume (x - z))).sub hρlp
    have hηeq : η = δ ∘ (fun y : EuclideanSpace ℝ (Fin d) ↦ z - y) := by
      funext y
      change ρ (x - y) - ρ (z - y) = ρ ((z - y) + (x - z)) - ρ (z - y)
      rw [show (z - y) + (x - z) = x - y by abel]
    have hηnorm : eLpNorm η 2 volume = eLpNorm δ 2 volume := by
      rw [hηeq]
      exact eLpNorm_comp_measurePreserving hδmem.aestronglyMeasurable
        (volume.measurePreserving_sub_left z)
    have hδbound : (eLpNorm δ 2 volume).toReal ≤ ‖x - z‖ * Ng := by
      simpa only [δ, Ng] using
        uniform_smoothing_translation_bound_aux ρ (gradient ρ) hρlp hgradlp hρweak (x - z)
    have hηbound : (eLpNorm η 2 volume).toReal ≤ ‖x - z‖ * Ng := by
      rw [hηnorm]
      exact hδbound
    have hprod : Integrable (fun y ↦ ρ (x - y) * f y) volume := by
      have hm : MemLp (fun y ↦ ρ (x - y)) 2 volume :=
        hρlp.comp_measurePreserving (volume.measurePreserving_sub_left x)
      exact hm.integrable_mul hf
    have hprod' : Integrable (fun y ↦ ρ (z - y) * f y) volume := by
      have hm : MemLp (fun y ↦ ρ (z - y)) 2 volume :=
        hρlp.comp_measurePreserving (volume.measurePreserving_sub_left z)
      exact hm.integrable_mul hf
    have hSdiff : S x - S z = ∫ y, η y * f y ∂volume := by
      calc
        S x - S z =
            (∫ y, ρ (x - y) * f y ∂volume) -
              (∫ y, ρ (z - y) * f y ∂volume) := rfl
        _ = ∫ y, (ρ (x - y) * f y - ρ (z - y) * f y) ∂volume :=
          (integral_sub hprod hprod').symm
        _ = ∫ y, η y * f y ∂volume := by
          apply integral_congr_ae
          filter_upwards with y
          dsimp [η]
          ring
    have hpoint : |S x - S z| ≤
        (C : ℝ) * (eLpNorm f 2 volume).toReal * ‖x - z‖ := by
      calc
        |S x - S z| ≤
            (eLpNorm η 2 volume).toReal * (eLpNorm f 2 volume).toReal := by
          rw [hSdiff]
          exact uniform_smoothing_integral_product_l2_bound η f hηmem hf
        _ ≤ (‖x - z‖ * Ng) * (eLpNorm f 2 volume).toReal :=
          mul_le_mul_of_nonneg_right hηbound (ENNReal.toReal_nonneg)
        _ ≤ (‖x - z‖ * (C : ℝ)) * (eLpNorm f 2 volume).toReal := by
          gcongr
        _ = (C : ℝ) * (eLpNorm f 2 volume).toReal * ‖x - z‖ := by ring
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs,
      NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal]
    exact hpoint
  exact ⟨hScont, hsup', hLipschitz⟩

end PaperFormalization.Internal

end
