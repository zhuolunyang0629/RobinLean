module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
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

/-!
# A derivative bound for the smooth step function
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal Interval

namespace PaperFormalization.Internal

section Step

/-- A bound on the derivative of the smooth step function. -/
theorem section5AffineBridge_step_deriv_bound :
    ∃ Cθ : ℝ, 0 ≤ Cθ ∧ ∀ y : ℝ, |deriv Real.smoothTransition y| ≤ Cθ ∧
      (y < 0 ∨ 1 < y → deriv Real.smoothTransition y = 0) := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hz : ∀ y : ℝ, (y < 0 ∨ 1 < y) → deriv Real.smoothTransition y = 0 := by
    intro y hy
    rcases hy with hy | hy
    · have : Real.smoothTransition =ᶠ[nhds y] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hy)
          fun z hz => Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
      simpa using this.deriv_eq
    · have : Real.smoothTransition =ᶠ[nhds y] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hy)
          fun z hz => Real.smoothTransition.one_of_one_le (le_of_lt hz)
      simpa using this.deriv_eq
  refine ⟨max C 0, le_max_right _ _, fun y => ⟨?_, hz y⟩⟩
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · exact (by simpa using hC y hy : |deriv Real.smoothTransition y| ≤ C).trans (le_max_left _ _)
  · have : y < 0 ∨ 1 < y := by
      simp only [mem_Icc, not_and_or, not_le] at hy; exact hy
    rw [hz y this]; simp

end Step

end PaperFormalization.Internal
