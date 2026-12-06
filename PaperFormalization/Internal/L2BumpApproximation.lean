module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Normalized bump averages of L² translations

The continuous family of actual measure-preserving L² translations can be
averaged against normalized bump kernels. These genuine Bochner averages
converge to the original class as the outer radii tend to zero.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped Topology Convolution

namespace PaperFormalization.Internal

/-- Normalized bump averages of actual L² translations are integrable and
converge in L² to the original class when the support radii tend to zero. -/
theorem integrable_normed_bump_l2_translation_and_tendsto
    {d : ℕ} {F ι : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (φ : ι → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {l : Filter ι} (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) :
    let τ : EuclideanSpace ℝ (Fin d) →
        Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      fun y => Lp.compMeasurePreserving (fun x => x - y)
        (measurePreserving_sub_right volume y) u
    (∀ i, Integrable (fun y => (φ i).normed volume y • τ y) volume) ∧
      Tendsto (fun i => ∫ y, (φ i).normed volume y • τ y ∂volume) l (𝓝 u) := by
  let τ : EuclideanSpace ℝ (Fin d) →
      Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun y => Lp.compMeasurePreserving (fun x => x - y)
      (measurePreserving_sub_right volume y) u
  change (∀ i, Integrable (fun y => (φ i).normed volume y • τ y) volume) ∧
    Tendsto (fun i => ∫ y, (φ i).normed volume y • τ y ∂volume) l (𝓝 u)
  let T : EuclideanSpace ℝ (Fin d) →
      C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) :=
    fun y => ⟨fun x => x - y, continuous_id.sub continuous_const⟩
  have hT : Continuous T := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.sub continuous_fst
  have hτ : Continuous τ := by
    exact Continuous.compMeasurePreservingLp
      (f := fun _ : EuclideanSpace ℝ (Fin d) => u) (g := T)
      continuous_const hT (fun y => measurePreserving_sub_right volume y) (by simp)
  have hτ0 : τ 0 = u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving u
      (measurePreserving_sub_right volume (0 : EuclideanSpace ℝ (Fin d)))] with x hx
    change (τ 0) x = u (x - 0) at hx
    exact hx.trans (congrArg (fun z => u z) (sub_zero x))
  constructor
  · intro i
    exact ((φ i).continuous_normed.smul hτ).integrable_of_hasCompactSupport
      (φ i).hasCompactSupport_normed.smul_right
  · have ht := ContDiffBump.convolution_tendsto_right_of_continuous
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hφ
      (hτ.comp continuous_neg) 0
    simpa only [convolution_def, ContinuousLinearMap.lsmul_apply,
      Function.comp_apply, zero_sub, neg_neg, neg_zero, hτ0] using ht

end PaperFormalization.Internal

end
