module

public import PaperFormalization.Internal.UniformSmoothingBump
public import PaperFormalization.Internal.UniformSmoothingConvolution

/-!
# Uniform smoothing estimates

Whole-space translation, normalized bump error, and convolution regularity
for L² data.
-/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ContDiff NNReal ENNReal Convolution

namespace PaperFormalization.Internal

/-- A normalized bump average differs from the input by at most its outer radius
 times the L² norm of the weak gradient. -/
theorem uniform_smoothing_normalized_bump_error_bound
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfg : PaperFormalization.Sobolev.has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) f g)
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    (eLpNorm (fun x ↦ (∫ y, b.normed volume y * f (x - y) ∂volume) - f x)
      2 volume).toReal ≤ b.rOut * (eLpNorm g 2 volume).toReal := by
  exact uniform_smoothing_normalized_bump_error_bound_aux f g hf hg hfg b

/-- Smooth compact-kernel convolution is uniformly bounded and Lipschitz, with
constants controlled by the kernel and its gradient. -/
theorem uniform_smoothing_convolution_regular_lipschitz
    {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ) :
    ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, MemLp f 2 volume →
      let S : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun x ↦ ∫ y, ρ (x - y) * f y ∂volume
      ContDiff ℝ ∞ S ∧
      (∀ x, |S x| ≤ (C : ℝ) * (eLpNorm f 2 volume).toReal) ∧
      LipschitzWith (C * (eLpNorm f 2 volume).toNNReal) S := by
  exact uniform_smoothing_convolution_regular_lipschitz_aux ρ hρ hcρ

end PaperFormalization.Internal

end
