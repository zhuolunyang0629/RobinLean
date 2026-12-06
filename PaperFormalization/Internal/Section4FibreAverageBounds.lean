module

public import PaperFormalization.Internal.Section4FibreAveraging
public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Ring

/-! # Section 4 fibre AverageBounds

A closed-interval FTC representative differs from its mean by at most the L1
norm of its derivative. The extended essential-supremum estimate requires no
extra boundedness hypothesis.
-/

set_option autoImplicit false
@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

namespace PaperFormalization.Internal

theorem interval_representative_average_bound {ε : ℝ} (hε : 0 < ε)
    {f d w : ℝ → ℝ}
    (_hf : IntegrableOn f (Ioo (-ε) ε)) (hd : IntegrableOn d (Ioo (-ε) ε))
    (hwf : w =ᵐ[volume.restrict (Ioo (-ε) ε)] f)
    (hw : ContinuousOn w (Icc (-ε) ε))
    (hFTC : ∀ z₁ ∈ Icc (-ε) ε, ∀ z₂ ∈ Icc (-ε) ε,
      w z₂ - w z₁ = ∫ z in z₁..z₂, d z) :
    ∀ z ∈ Icc (-ε) ε,
      |w z - (2 * ε)⁻¹ * (∫ s in Ioo (-ε) ε, f s)| ≤
        ∫ s in Ioo (-ε) ε, |d s| := by
  let μ : Measure ℝ := volume.restrict (Ioo (-ε) ε)
  let C : ℝ := ∫ s, |d s| ∂μ
  have hdIcc : IntegrableOn (fun s => |d s|) (Icc (-ε) ε) :=
    (integrableOn_Icc_iff_integrableOn_Ioo).2 hd.abs
  have hpair (z : ℝ) (hz : z ∈ Icc (-ε) ε)
      (s : ℝ) (hs : s ∈ Icc (-ε) ε) : |w z - w s| ≤ C := by
    rw [hFTC s hs z hz]
    have hsub : Set.uIoc s z ⊆ Icc (-ε) ε :=
      uIoc_subset_uIcc.trans (uIcc_subset_Icc hs hz)
    calc
      _ ≤ ∫ q in Set.uIoc s z, |d q| :=
        by simpa only [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm_uIoc
            (f := d) (a := s) (b := z) (μ := volume))
      _ ≤ ∫ q in Icc (-ε) ε, |d q| := setIntegral_mono_set hdIcc
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (Filter.Eventually.of_forall fun _ hx => hsub hx)
      _ = C := integral_Icc_eq_integral_Ioo
  have hwint : Integrable w μ := hw.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hM : 0 < 2 * ε := mul_pos (by norm_num) hε
  have hμ : μ.real univ = 2 * ε := by
    change (μ univ).toReal = 2 * ε
    rw [show μ univ = volume (Ioo (-ε) ε) by simp [μ], Real.volume_Ioo,
      show ε - -ε = 2 * ε by ring, ENNReal.toReal_ofReal hM.le]
  intro z hz
  have hmean : (∫ s, w z - w s ∂μ) =
      (2 * ε) * (w z - (2 * ε)⁻¹ * ∫ s, f s ∂μ) := by
    rw [integral_sub (integrable_const _) hwint, integral_const, hμ,
      smul_eq_mul, integral_congr_ae hwf]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
  have hnorm : ‖∫ s, w z - w s ∂μ‖ ≤ μ.real univ * C := by
    have hbound : ∀ᵐ s ∂μ, ‖w z - w s‖ ≤ C := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hpair z hz s (Ioo_subset_Icc_self hs)
    simpa only [mul_comm] using norm_integral_le_of_norm_le_const hbound
  rw [hmean, Real.norm_eq_abs, abs_mul, abs_of_pos hM, hμ] at hnorm
  exact le_of_mul_le_mul_of_pos_left hnorm hM

theorem ofReal_integral_abs_le_interval_eLpNorm_top {ε : ℝ} (_hε : 0 < ε)
    {d : ℝ → ℝ} (hd : IntegrableOn d (Ioo (-ε) ε)) :
    ENNReal.ofReal (∫ s in Ioo (-ε) ε, |d s|) ≤
      ENNReal.ofReal (2 * ε) * eLpNorm d ∞ (volume.restrict (Ioo (-ε) ε)) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := 1) (q := ∞) le_top hd.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm hd.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hd] at h
  simpa [Real.norm_eq_abs, Measure.restrict_apply_univ, Real.volume_Ioo,
    sub_neg_eq_add, ← two_mul, mul_comm] using h

theorem interval_representative_average_bound_ennreal {ε : ℝ} (hε : 0 < ε)
    {f d w : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (-ε) ε)) (hd : IntegrableOn d (Ioo (-ε) ε))
    (hwf : w =ᵐ[volume.restrict (Ioo (-ε) ε)] f)
    (hw : ContinuousOn w (Icc (-ε) ε))
    (hFTC : ∀ z₁ ∈ Icc (-ε) ε, ∀ z₂ ∈ Icc (-ε) ε,
      w z₂ - w z₁ = ∫ z in z₁..z₂, d z) :
    ∀ z ∈ Icc (-ε) ε,
      ENNReal.ofReal |w z - (2 * ε)⁻¹ * (∫ s in Ioo (-ε) ε, f s)| ≤
        ENNReal.ofReal (2 * ε) * eLpNorm d ∞ (volume.restrict (Ioo (-ε) ε)) := by
  intro z hz
  exact (ENNReal.ofReal_le_ofReal
    (interval_representative_average_bound hε hf hd hwf hw hFTC z hz)).trans
      (ofReal_integral_abs_le_interval_eLpNorm_top hε hd)

end PaperFormalization.Internal
