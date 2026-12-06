module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperFormalization.Internal.GT836ReflectionTransport
public import PaperFormalization.Internal.GT836ReflectionCutoff
public import PaperFormalization.Internal.WeakGradientBasic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # GT 8.36 flat-boundary reflection: Tests -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff BigOperators

namespace PaperFormalization.Internal

/-- Reflection moves a point by twice its normal coordinate. -/
theorem gt836Reflection_displacement {n : ℕ} (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - gt836ReflectionIsometry j x‖ = 2 * |x j| := by
  have heq : x - gt836ReflectionIsometry j x =
      (2 * x j) • PiLp.single 2 j (1 : ℝ) := by
    ext i
    simp only [PiLp.sub_apply, gt836ReflectionIsometry_apply, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst i
      simp only [ite_true]
      ring
    · simp only [hij, ite_false, sub_self, mul_zero]
  rw [heq, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Compact C¹ functions have a global Lipschitz constant. -/
theorem gt836Reflection_test_lipschitz {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hcψ : HasCompactSupport ψ) :
    ∃ L : ℝ≥0, LipschitzWith L ψ := by
  obtain ⟨C, hC⟩ := (hψ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hcψ.fderiv ℝ)
  let L : ℝ≥0 := ⟨max 0 C, le_max_left _ _⟩
  refine ⟨L, lipschitzWith_of_nnnorm_fderiv_le (hψ.differentiable one_ne_zero) ?_⟩
  intro x
  exact_mod_cast (hC x).trans (le_max_right 0 C)

/-- The shrinking normal cutoff times the antisymmetric test is uniformly
bounded; its normal derivative contributes no limiting interface term. -/
theorem gt836ReflectionCutoffSlope_bound {n : ℕ} (j : Fin n)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ C)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0} (hψ : LipschitzWith L ψ)
    (m : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < x j) :
    ‖gt836ReflectionCutoffSlope j m x * (ψ x - ψ (gt836ReflectionIsometry j x))‖ ≤
      4 * C * (L : ℝ) := by
  let c : ℝ := (m : ℝ) + 1
  have hc : 0 < c := by dsimp only [c]; positivity
  by_cases hz : deriv Real.smoothTransition (c * x j - 1) = 0
  · simp only [gt836ReflectionCutoffSlope, ← show c = (m : ℝ) + 1 from rfl,
      hz, zero_mul, norm_zero]
    positivity
  have ht : c * x j ≤ 2 := by
    by_contra ht
    have ht' : 1 ≤ c * x j - 1 := by linarith only [le_of_not_ge ht]
    exact hz (gt836Reflection_transition_deriv_zero (Or.inr ht'))
  have hdiff : ‖ψ x - ψ (gt836ReflectionIsometry j x)‖ ≤
      (L : ℝ) * (2 * x j) := by
    simpa only [dist_eq_norm, gt836Reflection_displacement, abs_of_pos hx] using
      hψ.dist_le_mul x (gt836ReflectionIsometry j x)
  calc
    _ = ‖deriv Real.smoothTransition (c * x j - 1)‖ * c *
        ‖ψ x - ψ (gt836ReflectionIsometry j x)‖ := by
      change ‖(deriv Real.smoothTransition (c * x j - 1) * c) *
        (ψ x - ψ (gt836ReflectionIsometry j x))‖ = _
      simp only [norm_mul, Real.norm_eq_abs, abs_of_pos hc]
    _ ≤ C * c * ((L : ℝ) * (2 * x j)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hbound _) hc.le) hdiff
        (norm_nonneg _) (mul_nonneg hC hc.le)
    _ = (2 * C * (L : ℝ)) * (c * x j) := by ring
    _ ≤ (2 * C * (L : ℝ)) * 2 :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring
/-- Directional derivatives of compact C¹ tests belong to L-infinity. -/
theorem gt836Reflection_test_direction_memLp {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hcψ : HasCompactSupport ψ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    MemLp (fun x => fderiv ℝ ψ x v) ∞ μ := by
  exact ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_top_of_hasCompactSupport
    ((hcψ.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) (by simp)) μ

/-- The weak-gradient identity for an interior test, with the integral
restricted to the open domain. -/
theorem gt836Reflection_weak_test {n : ℕ}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : Sobolev.has_weak_gradient_on W u D)
    (v : EuclideanSpace ℝ (Fin n)) (φ : TestFunction W ℝ ⊤) :
    IntegrableOn (fun x => φ x * inner ℝ v (D x) + fderiv ℝ φ x v * u x) W ∧
    (∫ x in W, φ x * inner ℝ v (D x) + fderiv ℝ φ x v * u x) = 0 := by
  let Dφ : TestFunction W ℝ ⊤ := TestFunction.lineDerivCLM ℝ v φ
  have hDφ (x : EuclideanSpace ℝ (Fin n)) : Dφ x = fderiv ℝ φ x v := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ le_top]
  obtain ⟨hl, hr⟩ := integrable_test_products_of_has_weak_gradient_on h v φ
  have heq := h.2.2 v φ
  have hleft : (∫ x in W, φ x * inner ℝ v (D x)) =
      ∫ x, φ x * inner ℝ v (D x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [φ.zero_on_compl hx, Pi.zero_apply, zero_mul]
  have hright : (∫ x in W, Dφ x * u x) = ∫ x, Dφ x * u x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [Dφ.zero_on_compl hx, Pi.zero_apply, zero_mul]
  change Integrable (fun x => Dφ x * u x) volume at hr
  change (∫ x, φ x * inner ℝ v (D x)) = -(∫ x, Dφ x * u x) at heq
  simp only [hDφ] at hr hright heq
  refine ⟨hl.restrict.add hr.restrict, ?_⟩
  rw [integral_add hl.restrict hr.restrict, hleft, hright]
  exact add_eq_zero_iff_eq_neg.mpr heq

/-- Interior cutoffs of a full-ball test are genuine upper-half-ball tests. -/
@[expose] noncomputable def gt836ReflectionCutoffTest {n : ℕ} (j : Fin n) (r : ℝ)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hW : (W : Set _) = {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j})
    (m : ℕ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ Metric.ball 0 r) :
    TestFunction W ℝ ⊤ :=
  ⟨fun x => gt836ReflectionCutoff j m x * ψ x,
    (gt836ReflectionCutoff_contDiff j m).mul hψ, hcψ.mul_left, by
      intro x hx
      rw [hW]
      refine ⟨hsψ (tsupport_mul_subset_right hx), ?_⟩
      have hh := gt836ReflectionCutoff_support j m (tsupport_mul_subset_left hx)
      have hp : 0 < ((m : ℝ) + 1) := by positivity
      exact pos_of_mul_pos_right (zero_lt_one.trans_le hh) hp.le⟩

/-- Chain rule in a reflected direction. -/
theorem gt836Reflection_fderiv_comp_direction {n : ℕ} (j : Fin n)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y => ψ (gt836ReflectionIsometry j y)) x v =
      fderiv ℝ ψ (gt836ReflectionIsometry j x) (gt836ReflectionIsometry j v) := by
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v)
    ((hψ.differentiable one_ne_zero (gt836ReflectionIsometry j x)).hasFDerivAt.comp x
      ((gt836ReflectionIsometry j).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)).fderiv

end PaperFormalization.Internal
