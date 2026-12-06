module

public import PaperFormalization.Internal.Section3NeumannFormIdentity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 3 Neumann form, face step: one-dimensional integration by parts for absolutely
continuous fibre representatives (triangular Fubini) and the vertical fibre identity. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

theorem section3NF_interval_ibp {a b : ℝ} (hab : a ≤ b) {Φ Φ' d w : ℝ → ℝ}
    (hΦ : ∀ x ∈ Icc a b, HasDerivAt Φ (Φ' x) x) (hΦ' : ContinuousOn Φ' (Icc a b))
    (hd : IntegrableOn d (Ioo a b)) (hwc : ContinuousOn w (Icc a b))
    (hw : ∀ x ∈ Icc a b, w x - w a = ∫ z in a..x, d z) :
    ∫ x in Ioo a b, (Φ' x * w x + Φ x * d x) = Φ b * w b - Φ a * w a := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let K : ℝ × ℝ → ℝ := fun q => if q.1 < q.2 then d q.1 * Φ' q.2 else 0
  have hΦ'i : IntegrableOn Φ' (Ioo a b) := hΦ'.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hΦc : ContinuousOn Φ (Icc a b) := fun x hx => (hΦ x hx).continuousAt.continuousWithinAt
  have hK : Integrable K (μ.prod μ) := by
    have hbase := hd.mul_prod hΦ'i
    exact hbase.indicator (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hFTC (z x : ℝ) (hz : z ∈ Icc a b) (hx : x ∈ Icc a b) :
      (∫ y in z..x, Φ' y) = Φ x - Φ z := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro y hy
      apply hΦ y
      rcases le_total z x with hzx | hxz
      · rw [uIcc_of_le hzx] at hy; exact ⟨hz.1.trans hy.1, hy.2.trans hx.2⟩
      · rw [uIcc_of_ge hxz] at hy; exact ⟨hx.1.trans hy.1, hy.2.trans hz.2⟩
    · apply ContinuousOn.intervalIntegrable
      apply hΦ'.mono
      intro y hy
      rcases le_total z x with hzx | hxz
      · rw [uIcc_of_le hzx] at hy; exact ⟨hz.1.trans hy.1, hy.2.trans hx.2⟩
      · rw [uIcc_of_ge hxz] at hy; exact ⟨hx.1.trans hy.1, hy.2.trans hz.2⟩
  have hleft (z : ℝ) (hz : z ∈ Ioo a b) :
      (∫ x, K (z, x) ∂μ) = d z * (Φ b - Φ z) := by
    change (∫ x in Ioo a b, if z < x then d z * Φ' x else 0) = _
    have hpoint : (fun x => if z < x then d z * Φ' x else 0) =
        (Ioi z).indicator (fun x => d z * Φ' x) := rfl
    rw [hpoint, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    have hset : Ioi z ∩ Ioo a b = Ioo z b := by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      constructor
      · exact fun h => ⟨h.1, h.2.2⟩
      · exact fun h => ⟨h.1, hz.1.trans h.1, h.2⟩
    rw [hset, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hz.2.le,
      hFTC z b (Ioo_subset_Icc_self hz) (right_mem_Icc.2 hab)]
  have hright (x : ℝ) (hx : x ∈ Ioo a b) :
      (∫ z, K (z, x) ∂μ) = Φ' x * (w x - w a) := by
    change (∫ z in Ioo a b, if z < x then d z * Φ' x else 0) = _
    have hpoint : (fun z => if z < x then d z * Φ' x else 0) =
        (Iio x).indicator (fun z => d z * Φ' x) := rfl
    rw [hpoint, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hset : Iio x ∩ Ioo a b = Ioo a x := by
      ext z
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      constructor
      · exact fun h => ⟨h.2.1, h.1⟩
      · exact fun h => ⟨h.2, h.1, h.2.trans hx.2⟩
    rw [hset, integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx.1.le, hw x (Ioo_subset_Icc_self hx), mul_comm]
  have hswap := integral_integral_swap (f := fun z x => K (z, x)) hK
  have heq₁ : (∫ z, ∫ x, K (z, x) ∂μ ∂μ) = ∫ z in Ioo a b, d z * (Φ b - Φ z) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact hleft z hz
  have heq₂ : (∫ x, ∫ z, K (z, x) ∂μ ∂μ) = ∫ x in Ioo a b, Φ' x * (w x - w a) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hright x hx
  rw [heq₁, heq₂] at hswap
  have hΦd : IntegrableOn (fun x => Φ x * d x) (Ioo a b) := by
    have := hd.continuousOn_mul_of_subset hΦc isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
    exact this
  have hdΦ : IntegrableOn (fun z => d z * (Φ b - Φ z)) (Ioo a b) := by
    exact hd.mul_continuousOn_of_subset (g' := fun z => Φ b - Φ z)
      (continuousOn_const.sub hΦc) measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  have hΦ'w : IntegrableOn (fun x => Φ' x * (w x - w a)) (Ioo a b) :=
    ((hΦ'.mul (hwc.sub continuousOn_const)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hΦ'wa : IntegrableOn (fun x => Φ' x * w a) (Ioo a b) := hΦ'i.mul_const _
  have hint_d : (∫ z in Ioo a b, d z) = w b - w a := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      hw b (right_mem_Icc.2 hab)]
  have hint_Φ' : (∫ z in Ioo a b, Φ' z) = Φ b - Φ a := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      hFTC a b (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)]
  have e1 : (fun x => Φ' x * w x + Φ x * d x) =
      fun x => (Φ' x * (w x - w a) + Φ' x * w a) + Φ x * d x := by
    funext x; ring
  have e2 : (fun z => d z * (Φ b - Φ z)) = fun z => Φ b * d z - Φ z * d z := by
    funext z; ring
  have s1 : (∫ x in Ioo a b, (Φ' x * (w x - w a) + Φ' x * w a + Φ x * d x)) =
      (∫ x in Ioo a b, Φ' x * (w x - w a)) + (∫ x in Ioo a b, Φ' x * w a) +
        ∫ x in Ioo a b, Φ x * d x := by
    rw [integral_add _ hΦd, integral_add hΦ'w hΦ'wa]
    exact hΦ'w.add hΦ'wa
  rw [e1, s1, ← hswap, e2, integral_sub (hd.const_mul _) hΦd, integral_const_mul,
    integral_mul_const, hint_d, hint_Φ']
  ring

/-- FTC on `(a, b)` for a `C¹` function. -/
theorem section3NF_interval_ftc {a b : ℝ} (hab : a ≤ b) {Θ Θ' : ℝ → ℝ}
    (hΘ : ∀ x ∈ Icc a b, HasDerivAt Θ (Θ' x) x) (hΘ' : ContinuousOn Θ' (Icc a b)) :
    ∫ x in Ioo a b, Θ' x = Θ b - Θ a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro y hy
    rw [uIcc_of_le hab] at hy
    exact hΘ y hy
  · exact (hΘ'.mono (by rw [uIcc_of_le hab])).intervalIntegrable

/-- The vertical fibre identity: integration by parts of `∂ₙ(φ ζ w) − ∂ₙ(ϑ ζ)` on `(-r, r)`. -/
theorem section3NF_fibre_ibp {r γ S0 S1 H0 H1 : ℝ} (hr : 0 < r)
    {ζf ζf' fw dw w : ℝ → ℝ}
    (hζ : ∀ s, HasDerivAt ζf (ζf' s) s) (hζ' : Continuous ζf')
    (hdw : IntegrableOn dw (Ioo (-r) r))
    (hwc : ContinuousOn w (Icc (-r) r))
    (hw : ∀ z₁ ∈ Icc (-r) r, ∀ z₂ ∈ Icc (-r) r, w z₂ - w z₁ = ∫ z in z₁..z₂, dw z)
    (hae : w =ᵐ[volume.restrict (Ioo (-r) r)] fw) :
    (∫ s in Ioo (-r) r, r * γ⁻¹ *
      ((((S0 + S1) / (2 * r)) * ζf s +
          (((s + r) / (2 * r)) * S0 - (1 - (s + r) / (2 * r)) * S1) * ζf' s) * fw s +
        (((s + r) / (2 * r)) * S0 - (1 - (s + r) / (2 * r)) * S1) * ζf s * dw s -
        (((S0 * H0 + S1 * H1) / (2 * r)) * ζf s +
          (((s + r) / (2 * r)) * S0 * H0 - (1 - (s + r) / (2 * r)) * S1 * H1) * ζf' s))) =
      r * γ⁻¹ * (S0 * ζf r * (w r - H0) + S1 * ζf (-r) * (w (-r) - H1)) := by
  have hrr : -r ≤ r := by linarith
  have hlam : ∀ s, HasDerivAt (fun s : ℝ => (s + r) / (2 * r)) (1 / (2 * r)) s := fun s =>
    ((hasDerivAt_id' s).add_const r).div_const (2 * r)
  have hΦ : ∀ s, HasDerivAt
      (fun s => (((s + r) / (2 * r)) * S0 - (1 - (s + r) / (2 * r)) * S1) * ζf s)
      (((S0 + S1) / (2 * r)) * ζf s +
        (((s + r) / (2 * r)) * S0 - (1 - (s + r) / (2 * r)) * S1) * ζf' s) s := by
    intro s
    have h1 := (((hlam s).mul_const S0).sub (((hlam s).const_sub 1).mul_const S1)).mul (hζ s)
    convert h1 using 1
    simp only [Pi.sub_apply]
    field_simp
    ring
  have hΘ : ∀ s, HasDerivAt
      (fun s => (((s + r) / (2 * r)) * S0 * H0 - (1 - (s + r) / (2 * r)) * S1 * H1) * ζf s)
      (((S0 * H0 + S1 * H1) / (2 * r)) * ζf s +
        (((s + r) / (2 * r)) * S0 * H0 - (1 - (s + r) / (2 * r)) * S1 * H1) * ζf' s) s := by
    intro s
    have h1 := ((((hlam s).mul_const S0).mul_const H0).sub
      ((((hlam s).const_sub 1).mul_const S1).mul_const H1)).mul (hζ s)
    convert h1 using 1
    simp only [Pi.sub_apply]
    field_simp
    ring
  have hζc : Continuous ζf := continuous_iff_continuousAt.2 fun s => (hζ s).continuousAt
  have hΦ'c : Continuous (fun s => ((S0 + S1) / (2 * r)) * ζf s +
      (((s + r) / (2 * r)) * S0 - (1 - (s + r) / (2 * r)) * S1) * ζf' s) := by fun_prop
  have hΘ'c : Continuous (fun s => ((S0 * H0 + S1 * H1) / (2 * r)) * ζf s +
      (((s + r) / (2 * r)) * S0 * H0 - (1 - (s + r) / (2 * r)) * S1 * H1) * ζf' s) := by fun_prop
  have hibp := section3NF_interval_ibp hrr (fun x _ => hΦ x) hΦ'c.continuousOn hdw hwc
    (fun x hx => hw (-r) (left_mem_Icc.2 hrr) x hx)
  have hftc := section3NF_interval_ftc hrr (fun x _ => hΘ x) hΘ'c.continuousOn
  have hA : IntegrableOn (fun s => (((S0 + S1) / (2 * r)) * ζf s +
      (((s + r) / (2 * r)) * S0 - (1 - (s + r) / (2 * r)) * S1) * ζf' s) * w s +
      (((s + r) / (2 * r)) * S0 - (1 - (s + r) / (2 * r)) * S1) * ζf s * dw s) (Ioo (-r) r) := by
    refine IntegrableOn.add ?_ ?_
    · exact ((hΦ'c.continuousOn.mul hwc).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · exact hdw.continuousOn_mul_of_subset (by fun_prop : Continuous fun s =>
        (((s + r) / (2 * r)) * S0 - (1 - (s + r) / (2 * r)) * S1) * ζf s).continuousOn
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hB : IntegrableOn (fun s => ((S0 * H0 + S1 * H1) / (2 * r)) * ζf s +
      (((s + r) / (2 * r)) * S0 * H0 - (1 - (s + r) / (2 * r)) * S1 * H1) * ζf' s)
      (Ioo (-r) r) :=
    (hΘ'c.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hcongr : (∫ s in Ioo (-r) r, r * γ⁻¹ *
      ((((S0 + S1) / (2 * r)) * ζf s +
          (((s + r) / (2 * r)) * S0 - (1 - (s + r) / (2 * r)) * S1) * ζf' s) * fw s +
        (((s + r) / (2 * r)) * S0 - (1 - (s + r) / (2 * r)) * S1) * ζf s * dw s -
        (((S0 * H0 + S1 * H1) / (2 * r)) * ζf s +
          (((s + r) / (2 * r)) * S0 * H0 - (1 - (s + r) / (2 * r)) * S1 * H1) * ζf' s))) =
      ∫ s in Ioo (-r) r, r * γ⁻¹ *
      ((((S0 + S1) / (2 * r)) * ζf s +
          (((s + r) / (2 * r)) * S0 - (1 - (s + r) / (2 * r)) * S1) * ζf' s) * w s +
        (((s + r) / (2 * r)) * S0 - (1 - (s + r) / (2 * r)) * S1) * ζf s * dw s -
        (((S0 * H0 + S1 * H1) / (2 * r)) * ζf s +
          (((s + r) / (2 * r)) * S0 * H0 - (1 - (s + r) / (2 * r)) * S1 * H1) * ζf' s)) := by
    apply integral_congr_ae
    filter_upwards [hae] with s hs
    rw [hs]
  rw [hcongr, integral_const_mul, integral_sub hA hB, hibp, hftc]
  have e1 : (r + r) / (2 * r) = 1 := by field_simp; ring
  have e0 : (-r + r) / (2 * r) = 0 := by rw [neg_add_cancel, zero_div]
  rw [e1, e0]
  ring

end PaperFormalization.Internal
