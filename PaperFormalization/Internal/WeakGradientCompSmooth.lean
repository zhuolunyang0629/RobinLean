module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import PaperFormalization.Internal.WeakGradientBasic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# The classical pullback identity on an open source

C¹ regularity only on the open source suffices for integration by parts against
its smooth tests. The classical chain rule identifies the pullback gradient
with the adjoint derivative applied to the original gradient.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev
open scoped Topology NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

/-- Classical C¹ regularity on an open set gives the weak identity on that set. -/
theorem has_weak_gradient_on_gradient_of_contDiffOn
    {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f Ω) :
    has_weak_gradient_on Ω f (gradient f) := by
  have hfc := hf.continuousOn
  have hgc : ContinuousOn (gradient f) Ω :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  have hfl := hfc.locallyIntegrableOn Ω.isOpen.measurableSet (μ := volume)
  refine ⟨hfl, hgc.locallyIntegrableOn Ω.isOpen.measurableSet, ?_⟩
  intro v φ
  have hφderiv (x : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤) x = fderiv ℝ φ x v := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ le_top]
  have hdirc : ContinuousOn (fun x => fderiv ℝ f x v) Ω :=
    (hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const
  have hdirl := hdirc.locallyIntegrableOn Ω.isOpen.measurableSet (μ := volume)
  have hφ'f : Integrable (fun x => fderiv ℝ φ x v * f x) volume := by
    simpa only [smul_eq_mul, hφderiv] using
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤).integrable_smul hfl
  have hφf' : Integrable (fun x => φ x * fderiv ℝ f x v) volume := by
    simpa only [smul_eq_mul] using φ.integrable_smul hdirl
  have hφf : Integrable (fun x => φ x * f x) volume := by
    simpa only [smul_eq_mul] using φ.integrable_smul hfl
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hφ'f hφf' hφf
    (fun x _ => (φ.contDiff.of_le (by simp) : ContDiff ℝ 1 φ).differentiable_one x)
    (fun x hx => (hf.differentiableOn one_ne_zero x (φ.tsupport_subset hx)).differentiableAt
      (Ω.isOpen.mem_nhds (φ.tsupport_subset hx)))
  have hgrad (x : EuclideanSpace ℝ (Fin d)) :
      inner ℝ v (gradient f x) = fderiv ℝ f x v := by
    rw [real_inner_comm, inner_gradient_left]
  simpa only [hgrad, hφderiv] using hparts

/-- The classical gradient of a pullback is the adjoint derivative applied to the gradient. -/
theorem gradient_comp_eq_adjoint_fderiv
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f (X y)) (hX : DifferentiableAt ℝ X y) :
    gradient (f ∘ X) y = (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (gradient f (X y)) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, ContinuousLinearMap.adjoint_inner_left, inner_gradient_left,
    fderiv_comp y hf hX]
  rfl

/-- The classical pullback identity uses only C¹ regularity of the map on its open source. -/
theorem has_weak_gradient_on_comp_contDiffOn
    {d : ℕ} (Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 1 f) (hX : ContDiffOn ℝ 1 X Y) :
    has_weak_gradient_on Y (f ∘ X)
      (fun y => (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (gradient f (X y))) := by
  have hw := has_weak_gradient_on_gradient_of_contDiffOn Y (hf.comp_contDiffOn hX)
  apply (has_weak_gradient_on_congr_ae Filter.EventuallyEq.rfl _).mp hw
  filter_upwards [ae_restrict_mem Y.isOpen.measurableSet] with y hy
  exact gradient_comp_eq_adjoint_fderiv (hf.differentiable_one (X y))
    ((hX.differentiableOn one_ne_zero y hy).differentiableAt (Y.isOpen.mem_nhds hy))

end PaperFormalization.Internal

end
