module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Shear integration by parts for the slab integrand

The derivative of the sheared integrand integrates to the Leibniz boundary terms.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal Interval

namespace PaperFormalization.Internal

section Leibniz

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Pointwise value of the derivative of the shear integrand in direction `b`. -/
theorem section5AffineBridge_shear_eval
    {P : H × ℝ → ℝ} (hP : ContDiff ℝ 1 P) (t : H) (b : H) (lo hi lo' hi' : ℝ) :
    ∫ θ in (0 : ℝ)..1,
      ((hi - lo) * fderiv ℝ P (t, (hi - lo) * θ + lo) (b, θ * (hi' - lo') + lo') +
        P (t, (hi - lo) * θ + lo) * (hi' - lo')) =
      (∫ s in lo..hi, fderiv ℝ P (t, s) (b, 0)) + P (t, hi) * hi' - P (t, lo) * lo' := by
  have hPd : Differentiable ℝ P := hP.differentiable one_ne_zero
  have hPc : Continuous P := hP.continuous
  have hDc : Continuous (fderiv ℝ P) := hP.continuous_fderiv one_ne_zero
  set δ := hi - lo with hδ
  set e := hi' - lo' with he
  let x : ℝ → ℝ := fun θ => δ * θ + lo
  let q : ℝ → ℝ := fun θ => P (t, x θ)
  let Ps : ℝ → ℝ := fun θ => fderiv ℝ P (t, x θ) (0, 1)
  let Pt : ℝ → ℝ := fun θ => fderiv ℝ P (t, x θ) (b, 0)
  have hx : ∀ θ, HasDerivAt x δ θ := fun θ => by
    simpa [x] using ((hasDerivAt_id θ).const_mul δ).add_const lo
  have hq : ∀ θ, HasDerivAt q (Ps θ * δ) θ := fun θ => by
    have h1 : HasDerivAt (fun θ => (t, x θ)) ((0 : H), δ) θ :=
      (hasDerivAt_const θ t).prodMk (hx θ)
    have h2 := (hPd (t, x θ)).hasFDerivAt.comp_hasDerivAt θ h1
    have h3 : ((0 : H), δ) = δ • ((0 : H), (1 : ℝ)) := by ext <;> simp
    rw [h3, map_smul, smul_eq_mul, mul_comm] at h2
    exact h2
  have hw : ∀ θ, HasDerivAt (fun θ => θ * e + lo') e θ := fun θ => by
    simpa using ((hasDerivAt_id θ).mul_const e).add_const lo'
  have hprod : ∀ θ, HasDerivAt (fun θ => q θ * (θ * e + lo'))
      (Ps θ * δ * (θ * e + lo') + q θ * e) θ := fun θ => (hq θ).mul (hw θ)
  have hlin : ∀ θ, fderiv ℝ P (t, x θ) (b, θ * e + lo') =
      Pt θ + (θ * e + lo') * Ps θ := fun θ => by
    have : ((b, θ * e + lo') : H × ℝ) = (b, 0) + (θ * e + lo') • ((0 : H), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul]; simp [Pt, Ps]
  have hcont : Continuous (fun θ => Ps θ * δ * (θ * e + lo') + q θ * e) := by
    have : Continuous x := by fun_prop
    have hPs : Continuous Ps := by
      have : Continuous (fun θ => fderiv ℝ P (t, x θ)) :=
        hDc.comp (continuous_const.prodMk this)
      exact (ContinuousLinearMap.apply ℝ ℝ ((0 : H), (1 : ℝ))).continuous.comp this
    have hq' : Continuous q := hPc.comp (continuous_const.prodMk this)
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun θ _ => hprod θ) (hcont.intervalIntegrable _ _)
  have hPt : Continuous Pt := by
    have : Continuous x := by fun_prop
    have : Continuous (fun θ => fderiv ℝ P (t, x θ)) :=
      hDc.comp (continuous_const.prodMk this)
    exact (ContinuousLinearMap.apply ℝ ℝ (b, (0 : ℝ))).continuous.comp this
  have hsub : (∫ θ in (0 : ℝ)..1, δ * Pt θ) = ∫ s in lo..hi, fderiv ℝ P (t, s) (b, 0) := by
    have := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
      (f := fun s : ℝ => fderiv ℝ P (t, s) (b, 0)) δ lo
    simpa [Pt, x, hδ] using this
  have hexp : ∀ θ, δ * fderiv ℝ P (t, δ * θ + lo) (b, θ * e + lo') +
      P (t, δ * θ + lo) * e =
      δ * Pt θ + (Ps θ * δ * (θ * e + lo') + q θ * e) := fun θ => by
    have := hlin θ
    simp only [x] at this
    rw [this]; simp only [Pt, Ps, q, x]; ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_add (f := fun θ => δ * Pt θ)
    (g := fun θ => Ps θ * δ * (θ * e + lo') + q θ * e)
    ((continuous_const.mul hPt).intervalIntegrable _ _) (hcont.intervalIntegrable _ _), hsub, hFTC]
  simp only [q, x, he]
  simp only [mul_zero, zero_add, mul_one, zero_mul]
  have e1 : δ + lo = hi := by simp [hδ]
  rw [e1]
  ring

end Leibniz

end PaperFormalization.Internal
