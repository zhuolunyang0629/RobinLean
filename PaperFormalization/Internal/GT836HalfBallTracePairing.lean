module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Normed.Group.Indicator
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # V09b: `L²` pairings with a fixed function

Generic helpers: the pairing `f ↦ ∫ ψ f` is an inner product, hence continuous on `L²`; a restriction to
a measurable subset can be moved into an indicator; bounded indicators are square integrable. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836TraceChart

/-- An `L²` pairing with a fixed square-integrable real function is an inner product. -/
theorem integral_mul_eq_inner {α : Type*} [MeasurableSpace α] {μ : Measure α} {ψ : α → ℝ}
    (hP : MemLp ψ 2 μ) (f : Lp ℝ 2 μ) :
    ∫ x, ψ x * f x ∂μ = inner ℝ (hP.toLp ψ) f := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hP.coeFn_toLp] with x hx
  have h1 : inner ℝ ((hP.toLp ψ : α → ℝ) x) ((f : α → ℝ) x) = inner ℝ (ψ x) ((f : α → ℝ) x) :=
    congrArg (fun a : ℝ => inner ℝ a ((f : α → ℝ) x)) hx
  rw [h1, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Pairing with a fixed square-integrable real function is continuous on `L²`. -/
theorem continuous_integral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {ψ : α → ℝ}
    (hP : MemLp ψ 2 μ) : Continuous fun f : Lp ℝ 2 μ => ∫ x, ψ x * f x ∂μ := by
  have h : (fun f : Lp ℝ 2 μ => ∫ x, ψ x * f x ∂μ) = fun f => inner ℝ (hP.toLp ψ) f :=
    funext (integral_mul_eq_inner hP)
  rw [h]
  exact continuous_const.inner continuous_id

/-- Moving a restriction to a subset into an indicator. -/
theorem integral_restrict_eq_indicator {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S T : Set α} (hTm : MeasurableSet T) (hTS : T ⊆ S) (g f : α → ℝ) :
    ∫ x, g x * f x ∂μ.restrict T = ∫ x, T.indicator g x * f x ∂μ.restrict S := by
  have h1 : (fun x => T.indicator g x * f x) = T.indicator (fun x => g x * f x) := by
    funext x
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  rw [h1, integral_indicator hTm, Measure.restrict_restrict hTm, Set.inter_eq_left.mpr hTS]

/-- A bounded measurable function times an indicator is square integrable for a finite measure. -/
theorem memLp_indicator_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {T : Set α} (hTm : MeasurableSet T) {g : α → ℝ}
    (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    MemLp (T.indicator g) 2 μ :=
  MemLp.of_bound (hg.indicator hTm) C (ae_of_all _ fun x => (norm_indicator_le_norm_self g x).trans (hC x))

/-- Pairing a continuous family of `L²` classes with a fixed `L²` function is continuous. -/
theorem continuous_pairing_comp {Z α : Type*} [TopologicalSpace Z] [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg : MemLp g 2 μ) {L : Z → Lp ℝ 2 μ} (hL : Continuous L) :
    Continuous fun z => ∫ x, g x * (L z : α → ℝ) x ∂μ :=
  (continuous_integral_mul hg).comp hL

end PaperFormalization.Internal.GT836TraceChart

end
