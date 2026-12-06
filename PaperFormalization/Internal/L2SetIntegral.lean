module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Finite-set integrals of L² classes

Integration on a measurable set of finite measure is the concrete L²
pairing with its indicator. It therefore commutes with integrable
Banach-valued averages of L² classes without pointwise evaluation of a class.
-/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal

namespace PaperFormalization.Internal

/-- Pairing an L² class with the scalar indicator of a finite-measure set
is its actual Bochner integral on that set. -/
theorem lpPairing_indicatorConstLp_eq_setIntegral
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure α) {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
    (u : Lp F 2 μ) :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).lpPairing μ 2 2
      (indicatorConstLp 2 hs hμs (1 : ℝ)) u = ∫ x in s, u x ∂μ := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  calc
    _ = ∫ x, s.indicator (fun x => u x) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs)
        (hμs := hμs) (c := (1 : ℝ))] with x hx
      rw [ContinuousLinearMap.lsmul_apply, hx]
      by_cases hxs : x ∈ s
      · simp only [Set.indicator_of_mem hxs, one_smul]
      · simp only [Set.indicator_of_notMem hxs, zero_smul]
    _ = _ := integral_indicator hs

/-- A finite-set integral commutes with an integrable average in L².
The pointwise representative appears only under the finite-set integral. -/
theorem setIntegral_integral_lp_eq_integral_setIntegral
    {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure α) (ν : Measure β) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
    (v : β → Lp F 2 μ) (hv : Integrable v ν) :
    (∫ x in s, (∫ y, v y ∂ν) x ∂μ) =
      ∫ y, (∫ x in s, v y x ∂μ) ∂ν := by
  let A : Lp F 2 μ →L[ℝ] F :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).lpPairing μ 2 2
      (indicatorConstLp 2 hs hμs (1 : ℝ))
  have hA (u : Lp F 2 μ) : A u = ∫ x in s, u x ∂μ :=
    lpPairing_indicatorConstLp_eq_setIntegral μ hs hμs u
  rw [← hA]
  calc
    A (∫ y, v y ∂ν) = ∫ y, A (v y) ∂ν := (A.integral_comp_comm hv).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun y => hA (v y)))

end PaperFormalization.Internal

end
