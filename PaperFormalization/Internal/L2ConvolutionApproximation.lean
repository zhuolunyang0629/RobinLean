module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import PaperFormalization.Internal.L2BumpApproximation
import PaperFormalization.Internal.L2ConvolutionRepresentative
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Group.Measure

/-!
# L² approximation by literal normalized bump convolutions

Each pointwise convolution represents the genuine L²-valued translation
average. This identifies its L² error with the distance of that class
average from the original class and transfers the class-level convergence.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped Topology

namespace PaperFormalization.Internal

/-- Literal normalized bump convolutions belong to L² and converge to the
original representative in the real L² seminorm as the outer radii shrink. -/
theorem memLp_normed_bump_convolution_and_tendsto_eLpNorm_sub
    {d : ℕ} {F ι : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (φ : ι → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {l : Filter ι} (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) :
    let f : ι → EuclideanSpace ℝ (Fin d) → F :=
      fun i x => ∫ y, (φ i).normed volume y • u (x - y) ∂volume
    (∀ i, MemLp (f i) 2 volume) ∧
      Tendsto (fun i => (eLpNorm (fun x => f i x - u x) 2 volume).toReal)
        l (𝓝 0) := by
  let f : ι → EuclideanSpace ℝ (Fin d) → F :=
    fun i x => ∫ y, (φ i).normed volume y • u (x - y) ∂volume
  change (∀ i, MemLp (f i) 2 volume) ∧
    Tendsto (fun i => (eLpNorm (fun x => f i x - u x) 2 volume).toReal)
      l (𝓝 0)
  let τ : EuclideanSpace ℝ (Fin d) →
      Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun y => Lp.compMeasurePreserving (fun x => x - y)
      (measurePreserving_sub_right volume y) u
  let A : ι → Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun i => ∫ y, (φ i).normed volume y • τ y ∂volume
  have hrep (i : ι) : (fun x => A i x) =ᵐ[volume] f i :=
    (integrable_smul_l2_translate_and_coeFn_integral_ae_eq u
      (φ i).continuous_normed (φ i).hasCompactSupport_normed).2
  have hmem (i : ι) : MemLp (f i) 2 volume :=
    (memLp_congr_ae (hrep i)).mp (Lp.memLp (A i))
  have hA : Tendsto A l (𝓝 u) :=
    (integrable_normed_bump_l2_translation_and_tendsto u φ hφ).2
  have hdist (i : ι) : dist (A i) u =
      (eLpNorm (fun x => f i x - u x) 2 volume).toReal := by
    rw [Lp.dist_def]
    exact congrArg ENNReal.toReal
      (eLpNorm_congr_ae ((hrep i).sub ae_eq_rfl))
  refine ⟨hmem, ?_⟩
  exact (tendsto_congr hdist).mp (tendsto_iff_dist_tendsto_zero.mp hA)

end PaperFormalization.Internal

end
