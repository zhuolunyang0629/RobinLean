module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
import PaperFormalization.Internal.H1Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Smooth convolution with the kernel on the left

The literal scalar and vector convolution formulas use the same kernel and
translation convention as the L² averages.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev
open scoped ContDiff Convolution

namespace PaperFormalization.Internal

/-- Smooth compactly supported convolution preserves a whole-space weak
gradient, with the kernel in the averaging variable in both formulas. -/
theorem contDiff_and_hasGradientAt_convolution_left
    {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) f g)
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ) :
    ContDiff ℝ ∞ (fun x => ∫ y, ρ y * f (x - y) ∂volume) ∧
      ∀ x, HasGradientAt (fun z => ∫ y, ρ y * f (z - y) ∂volume)
        (∫ y, ρ y • g (x - y) ∂volume) x := by
  have hf : LocallyIntegrable f volume := locallyIntegrableOn_univ.mp hfg.1
  have hf_eq : (fun z => ∫ y, ρ y * f (z - y) ∂volume) =
      (fun z => ∫ y, f y * ρ (z - y) ∂volume) := by
    funext z
    change (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) z = _
    rw [convolution_mul_swap]
    simp only [mul_comm]
  have hg_eq (x : EuclideanSpace ℝ (Fin d)) :
      (∫ y, ρ y • g (x - y) ∂volume) =
        ∫ y, ρ (x - y) • g y ∂volume := by
    exact convolution_lsmul_swap (𝕜 := ℝ) (μ := volume) (f := ρ) (g := g) (x := x)
  constructor
  · exact hcρ.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hρ hf
  · intro x
    rw [hf_eq, hg_eq]
    exact hasGradientAt_convolution_of_has_weak_gradient_on_univ hfg hρ hcρ x

end PaperFormalization.Internal

end
