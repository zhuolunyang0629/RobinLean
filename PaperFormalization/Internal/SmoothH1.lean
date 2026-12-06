module

public import PaperFormalization.Frozen.H1Membership
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Classical gradients and H¹ membership

The classical gradient of an ambient C¹ real function satisfies the literal
weak-gradient identity on every Euclidean open set. If the function also
has compact support, it and this gradient are square integrable there.
-/

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

/-- An ambient C¹ function has its classical gradient as a weak gradient
on every Euclidean open set. -/
theorem has_weak_gradient_on_gradient_of_contDiff
    {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) :
    has_weak_gradient_on Ω f (gradient f) := by
  have hgrad_cont : Continuous (gradient f) := by
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)
  have hfloc : LocallyIntegrableOn f (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    hf.continuous.locallyIntegrable.locallyIntegrableOn _
  refine ⟨hfloc, hgrad_cont.locallyIntegrable.locallyIntegrableOn _, ?_⟩
  intro v φ
  have hφderiv (x : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤) x =
        fderiv ℝ φ x v := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ le_top]
  have hdircont : Continuous (fun x => fderiv ℝ f x v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdirloc : LocallyIntegrableOn (fun x => fderiv ℝ f x v)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    hdircont.locallyIntegrable.locallyIntegrableOn _
  have hφ'f : Integrable (fun x => fderiv ℝ φ x v * f x) volume := by
    simpa only [smul_eq_mul, hφderiv] using
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤).integrable_smul hfloc
  have hφf' : Integrable (fun x => φ x * fderiv ℝ f x v) volume := by
    simpa only [smul_eq_mul] using φ.integrable_smul hdirloc
  have hφf : Integrable (fun x => φ x * f x) volume := by
    simpa only [smul_eq_mul] using φ.integrable_smul hfloc
  have hφdiff : Differentiable ℝ φ := (φ.contDiff.of_le (by simp)).differentiable_one
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hφ'f hφf' hφf
    (fun x _ => hφdiff x) (fun x _ => hf.differentiable_one x)
  have hgrad (x : EuclideanSpace ℝ (Fin d)) :
      inner ℝ v (gradient f x) = fderiv ℝ f x v := by
    rw [real_inner_comm, inner_gradient_left]
  simpa only [hgrad, hφderiv] using hparts

end PaperFormalization.Internal

end
