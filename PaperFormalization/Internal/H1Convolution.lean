module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Convolution of a function and its weak gradient

On the whole Euclidean space, convolution against a smooth compactly
supported kernel has the actual convolved weak gradient as its gradient.
-/

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Sobolev
open scoped ContDiff Convolution

namespace PaperFormalization.Internal

/-- Convolving a locally integrable function with a smooth compactly supported
kernel also convolves its given whole-space weak gradient. -/
theorem hasGradientAt_convolution_of_has_weak_gradient_on_univ
    {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) f g)
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z => ∫ y, f y * ρ (z - y) ∂volume)
      (∫ y, ρ (x - y) • g y ∂volume) x := by
  have hf : LocallyIntegrable f volume := by
    exact locallyIntegrableOn_univ.mp hfg.1
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
  let φ : TestFunction
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
    ⟨fun y => ρ (x - y), hρ.comp (contDiff_const.sub contDiff_id),
      hcρ.comp_homeomorph (Homeomorph.subLeft x), Set.subset_univ _⟩
  have hφ_apply (y : EuclideanSpace ℝ (Fin d)) : φ y = ρ (x - y) := rfl
  have hφ_deriv (v y : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction
        (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) y =
      -fderiv ℝ ρ (x - y) v := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ le_top]
    change fderiv ℝ (fun z => ρ (x - z)) y v = -fderiv ℝ ρ (x - y) v
    have hd : HasFDerivAt (fun z => ρ (x - z))
        ((fderiv ℝ ρ (x - y)).comp
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) y := by
      simpa only [Function.comp_def] using
        (hρ1.differentiable_one (x - y)).hasFDerivAt.comp y
          ((hasFDerivAt_id y).const_sub x)
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg]
  have hvec_int : Integrable (fun y => ρ (x - y) • g y) volume := by
    change Integrable (fun y => φ y • g y) volume
    exact φ.integrable_smul hfg.2.1
  have hweak (v : EuclideanSpace ℝ (Fin d)) :
      (∫ y, ρ (x - y) * inner ℝ v (g y) ∂volume) =
      ∫ y, f y * fderiv ℝ ρ (x - y) v ∂volume := by
    have hw := hfg.2.2 v φ
    simpa only [hφ_apply, hφ_deriv, neg_mul, mul_neg, integral_neg, neg_neg,
      mul_comm] using hw
  have hderiv_eq :
      (f ⋆[(ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin d)), volume]
        fderiv ℝ ρ) x =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (∫ y, ρ (x - y) • g y ∂volume) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hf
      (hcρ.fderiv ℝ) (hρ1.continuous_fderiv one_ne_zero)]
    rw [convolution_mul, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    calc
      (∫ y, f y * fderiv ℝ ρ (x - y) v ∂volume) =
          ∫ y, ρ (x - y) * inner ℝ v (g y) ∂volume := (hweak v).symm
      _ = inner ℝ v (∫ y, ρ (x - y) • g y ∂volume) := by
        simpa only [innerSL_apply_apply, inner_smul_right] using
          (innerSL ℝ v).integral_comp_comm hvec_int
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ)
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      (∫ y, ρ (x - y) • g y ∂volume)) x
  rw [← hderiv_eq]
  exact hcρ.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf hρ1 x

end PaperFormalization.Internal

end
