module

public import PaperFormalization.Internal.Section4FibreAveraging
public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Internal.Section4FibrePrimitiveTests
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Section 4 fibre Primitive

The L1 integral primitive has the required weak derivative by a triangular
Fubini calculation. Subtraction gives a continuous representative and the
fundamental theorem on the closed interval.
-/

set_option autoImplicit false
@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

namespace PaperFormalization.Internal

theorem interval_primitive_weak_identity {a b : ℝ} (_hab : a < b)
    {d : ℝ → ℝ} (hd : IntegrableOn d (Ioo a b))
    (η : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) :
    (∫ x in Ioo a b,
      (TestFunction.lineDerivCLM ℝ 1 η : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) x *
        (∫ z in a..x, d z)) = -(∫ x in Ioo a b, η x * d x) := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let Dη : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤ := TestFunction.lineDerivCLM ℝ 1 η
  let K : ℝ × ℝ → ℝ := fun q => if q.1 < q.2 then d q.1 * Dη q.2 else 0
  have hη : Integrable Dη μ :=
    Dη.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hK : Integrable K (μ.prod μ) := by
    have hbase := hd.mul_prod hη
    exact hbase.indicator (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hηb : η b = 0 := by
    exact η.zero_on_compl (by simp)
  have hder (x : ℝ) : HasDerivAt η (Dη x) x := by
    rw [show Dη x = deriv η x from testFunction_lineDeriv_one η x]
    exact (η.contDiff.differentiable (by simp) x).hasDerivAt
  have hleft (z : ℝ) (hz : z ∈ Ioo a b) :
      (∫ x, K (z, x) ∂μ) = -(η z * d z) := by
    change (∫ x in Ioo a b, if z < x then d z * Dη x else 0) = _
    have hpoint : (fun x => if z < x then d z * Dη x else 0) =
        (Ioi z).indicator (fun x => d z * Dη x) := rfl
    rw [hpoint, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    have hset : Ioi z ∩ Ioo a b = Ioo z b := by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      constructor
      · exact fun h => ⟨h.1, h.2.2⟩
      · exact fun h => ⟨h.1, hz.1.trans h.1, h.2⟩
    rw [hset, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hz.2.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hder x) (Dη.continuous.intervalIntegrable z b), hηb]
    ring
  have hright (x : ℝ) (hx : x ∈ Ioo a b) :
      (∫ z, K (z, x) ∂μ) = Dη x * (∫ z in a..x, d z) := by
    change (∫ z in Ioo a b, if z < x then d z * Dη x else 0) = _
    have hpoint : (fun z => if z < x then d z * Dη x else 0) =
        (Iio x).indicator (fun z => d z * Dη x) := rfl
    rw [hpoint, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hset : Iio x ∩ Ioo a b = Ioo a x := by
      ext z
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      constructor
      · exact fun h => ⟨h.2.1, h.1⟩
      · exact fun h => ⟨h.2, h.1, h.2.trans hx.2⟩
    rw [hset, integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx.1.le, mul_comm]
  have hswap := integral_integral_swap (f := fun z x => K (z, x)) hK
  have heq₁ : (∫ z, ∫ x, K (z, x) ∂μ ∂μ) =
      -(∫ z in Ioo a b, η z * d z) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact hleft z hz
  have heq₂ : (∫ x, ∫ z, K (z, x) ∂μ ∂μ) =
      ∫ x in Ioo a b, Dη x * (∫ z in a..x, d z) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hright x hx
  rw [heq₁, heq₂] at hswap
  exact hswap.symm

theorem exists_continuous_representative_of_interval_weak_derivative
    {a b : ℝ} (hab : a < b) {f d : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b)) (hd : IntegrableOn d (Ioo a b))
    (hw : ∀ η : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤,
      (∫ x in Ioo a b, η x * d x) =
        -(∫ x in Ioo a b,
          (TestFunction.lineDerivCLM ℝ 1 η : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) x * f x)) :
    ∃ w : ℝ → ℝ, w =ᵐ[volume.restrict (Ioo a b)] f ∧
      ContinuousOn w (Icc a b) ∧
      ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
        w z₂ - w z₁ = ∫ z in z₁..z₂, d z := by
  let F : ℝ → ℝ := fun x => ∫ z in a..x, d z
  have hdi : IntervalIntegrable d volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hd
  have hFc : ContinuousOn F (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hdi left_mem_uIcc
  have hFi : IntegrableOn F (Ioo a b) :=
    hFc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hzero : ∀ η : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤,
      (∫ x,
        (TestFunction.lineDerivCLM ℝ 1 η : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) x *
          (f x - F x)) = 0 := by
    intro η
    let Dη : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤ := TestFunction.lineDerivCLM ℝ 1 η
    have hfη : IntegrableOn (fun x => Dη x * f x) (Ioo a b) :=
      hf.mul_of_top_right Dη.memLp_top
    have hFη : IntegrableOn (fun x => Dη x * F x) (Ioo a b) :=
      hFi.mul_of_top_right Dη.memLp_top
    have hsupport : (∫ x, Dη x * (f x - F x)) =
        ∫ x in Ioo a b, Dη x * (f x - F x) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp only [Dη.zero_on_compl hx, Pi.zero_apply, zero_mul]
    rw [hsupport]
    simp_rw [mul_sub]
    rw [integral_sub hfη hFη]
    have h₁ := hw η
    have h₂ := interval_primitive_weak_identity hab hd η
    change (∫ x in Ioo a b, Dη x * F x) = -(∫ x in Ioo a b, η x * d x) at h₂
    linarith only [h₁, h₂]
  obtain ⟨c, hc⟩ := ae_const_of_interval_weak_derivative_zero hab (hf.sub hFi) hzero
  refine ⟨fun x => F x + c, ?_, hFc.add continuousOn_const, ?_⟩
  · filter_upwards [hc] with x hx
    change f x - F x = c at hx
    linarith only [hx]
  · intro z₁ hz₁ z₂ hz₂
    have hda (z : ℝ) (hz : z ∈ Icc a b) : IntervalIntegrable d volume a z := by
      apply hdi.mono_set
      rw [uIcc_of_le hab.le, uIcc_of_le hz.1]
      exact Icc_subset_Icc le_rfl hz.2
    have h := intervalIntegral.integral_interval_sub_left (hda z₂ hz₂) (hda z₁ hz₁)
    change F z₂ - F z₁ = _ at h
    simpa only [add_sub_add_right_eq_sub] using h

end PaperFormalization.Internal
