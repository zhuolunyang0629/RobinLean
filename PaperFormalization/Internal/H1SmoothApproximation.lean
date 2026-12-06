module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PaperFormalization.Internal.L2ConvolutionApproximation
import PaperFormalization.Internal.H1ConvolutionLeft
import PaperFormalization.Internal.SmoothH1

/-!
# Simultaneous whole-space approximation of a function and its weak gradient

The same normalized smooth kernels give actual smooth scalar convolutions,
with their actual vector convolutions as gradients. Both errors tend to zero
in L², with square integrability proved for every approximant.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization.Sobolev
open scoped ContDiff Topology

namespace PaperFormalization.Internal

/-- Normalized convolution approximates a whole-space H¹ pair by the same
smooth functions and gradients, with both actual L² errors tending to zero. -/
theorem smooth_convolution_weak_gradient_and_tendsto_l2
    {d : ℕ} {ι : Type*}
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2 volume)
    (hug : has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) u g)
    (φ : ι → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {l : Filter ι} (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) :
    let fₙ : ι → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun i x => ∫ y, (φ i).normed volume y * u (x - y) ∂volume
    let gₙ : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun i x => ∫ y, (φ i).normed volume y • g (x - y) ∂volume
    (∀ i, ContDiff ℝ ∞ (fₙ i) ∧
      MemLp (fₙ i) 2 volume ∧ MemLp (gₙ i) 2 volume ∧
      has_weak_gradient_on
        (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (fₙ i) (gₙ i) ∧
      ∀ x, HasGradientAt (fₙ i) (gₙ i x) x) ∧
    Tendsto (fun i => (eLpNorm (fun x => fₙ i x - u x) 2 volume).toReal)
      l (𝓝 0) ∧
    Tendsto (fun i => (eLpNorm (fun x => gₙ i x - g x) 2 volume).toReal)
      l (𝓝 0) := by
  let fₙ : ι → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i x => ∫ y, (φ i).normed volume y * u (x - y) ∂volume
  let gₙ : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun i x => ∫ y, (φ i).normed volume y • g (x - y) ∂volume
  change (∀ i, ContDiff ℝ ∞ (fₙ i) ∧
      MemLp (fₙ i) 2 volume ∧ MemLp (gₙ i) 2 volume ∧
      has_weak_gradient_on
        (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (fₙ i) (gₙ i) ∧
      ∀ x, HasGradientAt (fₙ i) (gₙ i x) x) ∧
    Tendsto (fun i => (eLpNorm (fun x => fₙ i x - u x) 2 volume).toReal)
      l (𝓝 0) ∧
    Tendsto (fun i => (eLpNorm (fun x => gₙ i x - g x) 2 volume).toReal)
      l (𝓝 0)
  have hfu : (∀ i, MemLp (fₙ i) 2 volume) ∧
      Tendsto (fun i => (eLpNorm (fun x => fₙ i x - u x) 2 volume).toReal)
        l (𝓝 0) := by
    simpa only [fₙ, smul_eq_mul] using
      memLp_normed_bump_convolution_and_tendsto_eLpNorm_sub u φ hφ
  have hgv : (∀ i, MemLp (gₙ i) 2 volume) ∧
      Tendsto (fun i => (eLpNorm (fun x => gₙ i x - g x) 2 volume).toReal)
        l (𝓝 0) :=
    memLp_normed_bump_convolution_and_tendsto_eLpNorm_sub g φ hφ
  refine ⟨?_, hfu.2, hgv.2⟩
  intro i
  have hs : ContDiff ℝ ∞ (fₙ i) ∧
      ∀ x, HasGradientAt (fₙ i) (gₙ i x) x :=
    contDiff_and_hasGradientAt_convolution_left hug
      (φ i).contDiff_normed (φ i).hasCompactSupport_normed
  have hgrad : gradient (fₙ i) = gₙ i :=
    funext fun x => (hs.2 x).gradient
  have hw := has_weak_gradient_on_gradient_of_contDiff
    (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hs.1.of_le (by simp))
  rw [hgrad] at hw
  exact ⟨hs.1, hfu.1 i, hgv.1 i, hw, hs.2⟩

end PaperFormalization.Internal

end
