module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import PaperFormalization.Internal.WeakGradientBasic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # GT 8.36 flat-boundary reflection: Cutoff -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff BigOperators

namespace PaperFormalization.Internal

theorem gt836Reflection_transition_deriv_zero {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  rcases ht with ht | ht
  · apply IsLocalMin.deriv_eq_zero
    apply Filter.Eventually.of_forall
    intro s
    rw [Real.smoothTransition.zero_of_nonpos ht]
    exact Real.smoothTransition.nonneg s
  · apply IsLocalMax.deriv_eq_zero
    apply Filter.Eventually.of_forall
    intro s
    rw [Real.smoothTransition.one_of_one_le ht]
    exact Real.smoothTransition.le_one s

theorem gt836Reflection_transition_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖deriv Real.smoothTransition t‖ ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    contDiff_one_iff_deriv.mp (Real.smoothTransition.contDiff : ContDiff ℝ 1 _) |>.2
  have hs : HasCompactSupport (deriv Real.smoothTransition) := by
    apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal
    · intro t ht
      change 0 ≤ t ∧ t ≤ 1
      by_contra h
      have hz : deriv Real.smoothTransition t = 0 :=
        gt836Reflection_transition_deriv_zero (by
          by_cases ht0 : 0 ≤ t
          · exact Or.inr (le_of_not_ge (fun ht1 => h ⟨ht0, ht1⟩))
          · exact Or.inl (le_of_not_ge ht0))
      exact ht hz
    · exact isClosed_Icc
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max 0 C, le_max_left _ _, fun t => (hC t).trans (le_max_right _ _)⟩

@[expose] noncomputable def gt836ReflectionCutoff {n : ℕ} (j : Fin n)
    (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.smoothTransition (((m : ℝ) + 1) * x j - 1)

@[expose] noncomputable def gt836ReflectionCutoffSlope {n : ℕ} (j : Fin n)
    (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv Real.smoothTransition (((m : ℝ) + 1) * x j - 1) * ((m : ℝ) + 1)

theorem gt836ReflectionCutoff_contDiff {n : ℕ} (j : Fin n) (m : ℕ) :
    ContDiff ℝ ∞ (gt836ReflectionCutoff j m) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff : ContDiff ℝ ∞ _)).sub contDiff_const)

theorem gt836ReflectionCutoff_range {n : ℕ} (j : Fin n) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ gt836ReflectionCutoff j m x ∧ gt836ReflectionCutoff j m x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem gt836ReflectionCutoff_support {n : ℕ} (j : Fin n) (m : ℕ) :
    tsupport (gt836ReflectionCutoff j m) ⊆
      {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ((m : ℝ) + 1) * x j} := by
  apply closure_minimal
  · intro x hx
    by_contra h
    exact hx (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)))
  · exact isClosed_le continuous_const (by fun_prop)

theorem gt836ReflectionCutoff_fderiv {n : ℕ} (j : Fin n) (m : ℕ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (gt836ReflectionCutoff j m) x v = gt836ReflectionCutoffSlope j m x * v j := by
  have ha : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) => ((m : ℝ) + 1) * y j - 1)
      (((m : ℝ) + 1) • EuclideanSpace.proj j) x :=
    (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.const_mul ((m : ℝ) + 1)).sub_const 1)
  have hh := ((Real.smoothTransition.contDiff : ContDiff ℝ 1 _).differentiable_one
    (((m : ℝ) + 1) * x j - 1)).hasDerivAt.comp_hasFDerivAt x ha
  change fderiv ℝ (Real.smoothTransition ∘
    (fun y : EuclideanSpace ℝ (Fin n) => ((m : ℝ) + 1) * y j - 1)) x v = _
  rw [hh.fderiv]
  change deriv Real.smoothTransition (((m : ℝ) + 1) * x j - 1) *
    (((m : ℝ) + 1) * v j) = _
  exact (mul_assoc _ _ _).symm

theorem gt836ReflectionCutoff_eventually_one {n : ℕ} (j : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < x j) :
    ∀ᶠ m : ℕ in atTop, gt836ReflectionCutoff j m x = 1 ∧
      gt836ReflectionCutoffSlope j m x = 0 := by
  have ht : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * x j) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const hx
  filter_upwards [ht.eventually (eventually_ge_atTop 2)] with m hm
  have hh : 1 ≤ ((m : ℝ) + 1) * x j - 1 := by linarith only [hm]
  exact ⟨Real.smoothTransition.one_of_one_le hh,
    by unfold gt836ReflectionCutoffSlope
       rw [gt836Reflection_transition_deriv_zero (Or.inr hh), zero_mul]⟩

end PaperFormalization.Internal
