module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The pointwise square estimate along a smooth Euclidean segment. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ContDiff

namespace PaperFormalization.Internal

theorem sq_abs_sub_le_segment_gradient
{d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ 1 f) (x a : EuclideanSpace ℝ (Fin d)) :
    |f (x + a) - f x| ^ 2 ≤
      ‖a‖ ^ 2 * ∫ t in (0 : ℝ)..1, ‖gradient f (x + t • a)‖ ^ 2 := by
  let q : ℝ → ℝ := fun t => inner ℝ a (gradient f (x + t • a))
  have hgradc : Continuous (gradient f) := by
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)
  have hline : Continuous (fun t : ℝ => x + t • a) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hqc : Continuous q := by
    change Continuous (fun t => inner ℝ a (gradient f (x + t • a)))
    exact continuous_inner.comp (Continuous.prodMk continuous_const (hgradc.comp hline))
  have hFTC : (∫ t in (0 : ℝ)..1, q t) = f (x + a) - f x := by
    simpa only [q, zero_smul, add_zero, one_smul] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (0 : ℝ)) (b := 1)
        (f := fun s : ℝ => f (x + s • a)) (f' := q)
        (by
          intro t ht
          have hcurve : HasDerivAt (fun s : ℝ => f (x + s • a))
              (fderiv ℝ f (x + t • a) a) t := by
            have hpath : HasDerivAt (fun s : ℝ => x + s • a) a t := by
              convert (((hasDerivAt_id' t).smul_const a).const_add x) using 1
              · ext s
                simp
            exact (hf.differentiable_one (x + t • a)).hasFDerivAt.comp_hasDerivAt t hpath
          have hval : fderiv ℝ f (x + t • a) a = q t := by
            change fderiv ℝ f (x + t • a) a = inner ℝ a (gradient f (x + t • a))
            rw [real_inner_comm, inner_gradient_left]
          simpa only [hval] using hcurve)
        (hqc.intervalIntegrable 0 1))
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hq2int : Integrable (fun t => q t ^ 2) ν := by
    have hloc : LocallyIntegrableOn (fun t => q t ^ 2) Set.univ volume :=
      (hqc.pow 2).locallyIntegrable.locallyIntegrableOn _
    exact (hloc.integrableOn_compact_subset (Set.subset_univ (Set.Icc (0 : ℝ) 1)) isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hqmem : MemLp q 2 ν := by
    rw [memLp_two_iff_integrable_sq hqc.aestronglyMeasurable]
    exact hq2int
  have hqabs : MemLp (fun t => |q t|) (ENNReal.ofReal (2 : ℝ)) ν := by
    simpa using hqmem.norm
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) ν := by
    simpa using (memLp_const (μ := ν) (1 : ℝ))
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun t => abs_nonneg (q t))
    (Filter.Eventually.of_forall fun _ => (zero_le_one : (0 : ℝ) ≤ 1)) hqabs hone
  have hsource : (∫ t in (0 : ℝ)..1, ‖gradient f (x + t • a)‖ ^ 2) =
      ∫ t, ‖gradient f (x + t • a)‖ ^ 2 ∂ν := by
    rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  have hnorm : ∫ t, |q t| ^ 2 ∂ν = ∫ t, q t ^ 2 ∂ν := by
    apply integral_congr_ae
    filter_upwards with t
    exact sq_abs (q t)
  have honeint : ∫ t, (1 : ℝ) ^ 2 ∂ν = 1 := by
    change (∫ t in Set.Ioc (0 : ℝ) 1, (1 : ℝ) ^ 2 ∂volume) = 1
    rw [setIntegral_const]
    simp
  have honeint' : ∫ t, (1 : ℝ) ∂ν = 1 := by
    simpa only [one_pow] using honeint
  have hnormint : ∫ t in (0 : ℝ)..1, |q t| = ∫ t, |q t| ∂ν := by
    rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  have hqpow : (∫ t, |q t| ^ (2 : ℝ) ∂ν) = ∫ t, |q t| ^ 2 ∂ν := by
    apply integral_congr_ae
    filter_upwards with t
    exact Real.rpow_natCast |q t| 2
  have hholder_bound : ∫ t in (0 : ℝ)..1, |q t| ≤
      (∫ t, q t ^ 2 ∂ν) ^ (1 / (2 : ℝ)) := by
    calc
      _ = ∫ t, |q t| ∂ν := hnormint
      _ = ∫ t, |q t| * 1 ∂ν := by simp
      _ ≤ (∫ t, |q t| ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) *
          (∫ t, (1 : ℝ) ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) := hholder
      _ = (∫ t, |q t| ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) := by
        simp only [Real.one_rpow, honeint', mul_one]
      _ = (∫ t, q t ^ 2 ∂ν) ^ (1 / (2 : ℝ)) := by
        rw [hqpow, hnorm]
  have hqint_nonneg : 0 ≤ ∫ t, q t ^ 2 ∂ν := integral_nonneg (fun t => sq_nonneg (q t))
  have hgradc2 : Continuous (fun t : ℝ => ‖gradient f (x + t • a)‖ ^ 2) :=
    (hgradc.comp hline).norm.pow 2
  have hgrad2int : Integrable (fun t : ℝ => ‖gradient f (x + t • a)‖ ^ 2) ν := by
    have hloc : LocallyIntegrableOn (fun t => ‖gradient f (x + t • a)‖ ^ 2) Set.univ volume :=
      hgradc2.locallyIntegrable.locallyIntegrableOn _
    exact (hloc.integrableOn_compact_subset (Set.subset_univ (Set.Icc (0 : ℝ) 1)) isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hqgradpoint (t : ℝ) : q t ^ 2 ≤ ‖a‖ ^ 2 * ‖gradient f (x + t • a)‖ ^ 2 := by
    have hinner := abs_real_inner_le_norm a (gradient f (x + t • a))
    have hqbound : |q t| ≤ ‖a‖ * ‖gradient f (x + t • a)‖ := by
      simpa only [q] using hinner
    calc
      q t ^ 2 = |q t| ^ 2 := (sq_abs (q t)).symm
      _ ≤ (‖a‖ * ‖gradient f (x + t • a)‖) ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 hqbound
      _ = ‖a‖ ^ 2 * ‖gradient f (x + t • a)‖ ^ 2 := by ring
  have hqgrad : ∫ t, q t ^ 2 ∂ν ≤ ‖a‖ ^ 2 * ∫ t, ‖gradient f (x + t • a)‖ ^ 2 ∂ν := by
    calc
      _ ≤ ∫ t, ‖a‖ ^ 2 * ‖gradient f (x + t • a)‖ ^ 2 ∂ν :=
        integral_mono_ae hq2int (hgrad2int.const_mul _) (Filter.Eventually.of_forall hqgradpoint)
      _ = _ := by rw [integral_const_mul]
  have habs : |f (x + a) - f x| ≤ ∫ t in (0 : ℝ)..1, |q t| := by
    rw [← hFTC]
    exact intervalIntegral.abs_integral_le_integral_abs (show (0 : ℝ) ≤ 1 by norm_num)
  have hsquare : |f (x + a) - f x| ^ 2 ≤ ∫ t, q t ^ 2 ∂ν := by
    have hh := (sq_le_sq₀ (abs_nonneg _) (Real.rpow_nonneg hqint_nonneg (1 / (2 : ℝ)))).2
      (habs.trans hholder_bound)
    have hhsqrt : |f (x + a) - f x| ^ 2 ≤ Real.sqrt (∫ t, q t ^ 2 ∂ν) ^ 2 := by
      simpa only [Real.sqrt_eq_rpow] using hh
    rw [Real.sq_sqrt hqint_nonneg] at hhsqrt
    exact hhsqrt
  calc
    |f (x + a) - f x| ^ 2 ≤ ∫ t, q t ^ 2 ∂ν := hsquare
    _ ≤ ‖a‖ ^ 2 * ∫ t, ‖gradient f (x + t • a)‖ ^ 2 ∂ν := hqgrad
    _ = ‖a‖ ^ 2 * ∫ t in (0 : ℝ)..1, ‖gradient f (x + t • a)‖ ^ 2 := by rw [hsource]

end PaperFormalization.Internal

end
