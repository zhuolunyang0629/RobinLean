module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # STEPW-S (Section 8): one-variable calculus for the oddness bound

If `f(0) = 0`, `f` is differentiable on `[0,1]` with `|f'(τ)| ≤ c |T| (a + τ²T²)^{-s}` on `(0,1]`, `0 ≤ s < 1/2`,
`a > 0`, then `|f(1)| ≤ c |T| (a + T²)^{-s} / (1 − 2s)` (the majorant `τ^{-2s}` is integrable). -/

set_option autoImplicit false

public section

open MeasureTheory Set intervalIntegral

namespace PaperFormalization.Internal

theorem section8_odd_pointwise {s a T τ : ℝ} (hs0 : 0 ≤ s) (ha : 0 < a) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    (a + τ ^ 2 * T ^ 2) ^ (-s) ≤ τ ^ (-(2 * s)) * (a + T ^ 2) ^ (-s) := by
  have hT : 0 ≤ T ^ 2 := sq_nonneg T
  have hx : 0 < τ ^ 2 * (a + T ^ 2) := by positivity
  have hle : τ ^ 2 * (a + T ^ 2) ≤ a + τ ^ 2 * T ^ 2 := by
    have : τ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h1 := Real.rpow_le_rpow_of_nonpos hx hle (by linarith : -s ≤ 0)
  rw [Real.mul_rpow (by positivity) (by positivity)] at h1
  have h2 : (τ ^ 2) ^ (-s) = τ ^ (-(2 * s)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]; norm_num
  rwa [h2] at h1

theorem section8_odd_path_bound {f f' : ℝ → ℝ} {c T a s : ℝ} (hc : 0 ≤ c) (hs0 : 0 ≤ s) (hs : s < 1 / 2)
    (ha : 0 < a) (hd : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' τ) τ)
    (hb : ∀ τ ∈ Ioc (0 : ℝ) 1, |f' τ| ≤ c * |T| * (a + τ ^ 2 * T ^ 2) ^ (-s))
    (h0 : f 0 = 0) :
    |f 1| ≤ c * |T| * (a + T ^ 2) ^ (-s) / (1 - 2 * s) := by
  set g : ℝ → ℝ := fun τ => (c * |T| * (a + T ^ 2) ^ (-s)) * τ ^ (-(2 * s)) with hg
  have hgi : IntervalIntegrable g volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -(2 * s))).const_mul _
  have hgb : ∀ τ ∈ Ioc (0 : ℝ) 1, |f' τ| ≤ g τ := by
    intro τ hτ
    refine (hb τ hτ).trans ?_
    have := section8_odd_pointwise (T := T) hs0 ha hτ.1 hτ.2
    rw [hg]; simp only
    have h0' : 0 ≤ c * |T| := by positivity
    calc c * |T| * (a + τ ^ 2 * T ^ 2) ^ (-s) ≤ c * |T| * (τ ^ (-(2 * s)) * (a + T ^ 2) ^ (-s)) :=
          mul_le_mul_of_nonneg_left this h0'
      _ = _ := by ring
  have hae : ∀ᵐ τ ∂volume, τ ∈ Ioc (0 : ℝ) 1 → f' τ = deriv f τ := by
    refine Filter.Eventually.of_forall fun τ hτ => ?_
    exact (hd τ ⟨hτ.1.le, hτ.2⟩).deriv.symm
  have hmeas : AEStronglyMeasurable f' (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (aestronglyMeasurable_deriv f (volume.restrict (Ioc (0 : ℝ) 1))).congr
      (show f' =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] deriv f from
        (ae_restrict_iff' measurableSet_Ioc).2 hae).symm
  have hint : IntervalIntegrable f' volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono' ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hgi) hmeas ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun τ hτ => by simpa [Real.norm_eq_abs] using hgb τ hτ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ => hd τ (by rwa [Set.uIcc_of_le zero_le_one] at hτ)) hint
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := f') (g := g) zero_le_one
    (Filter.Eventually.of_forall fun τ hτ => by simpa [Real.norm_eq_abs] using hgb τ hτ) hgi
  rw [hftc, h0, sub_zero, Real.norm_eq_abs] at hle
  refine hle.trans (le_of_eq ?_)
  rw [hg]
  simp only
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  have h1 : (-(2 * s) + 1) = 1 - 2 * s := by ring
  rw [h1, Real.one_rpow, Real.zero_rpow (by linarith)]
  field_simp
  ring

end PaperFormalization.Internal

end
