module

public import PaperFormalization.Internal.WeakGradientCompMeasure
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
# L² bounds for the adjoint derivative field

A C¹ map has a measurable adjoint derivative field on its open source.
A uniform operator-norm bound controls its action on vector-valued L² data
and preserves strong convergence to zero.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev
open scoped Topology NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

/-- Applying the adjoint derivative of a C¹ map with bounded derivative preserves L². -/
lemma memLp_two_adjoint_fderiv_apply
    {d : ℕ} {Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : ContDiffOn ℝ 1 X Y) {L : ℝ}
    (hXL : ∀ y ∈ (Y : Set (EuclideanSpace ℝ (Fin d))), ‖fderiv ℝ X y‖ ≤ L)
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hq : MemLp q 2 (volume.restrict Y)) :
    MemLp (fun y => (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (q y)) 2
      (volume.restrict Y) := by
  have hA := (ContinuousLinearMap.adjoint.continuous.comp_continuousOn
    (hX.continuousOn_fderiv_of_isOpen Y.isOpen le_rfl)).aestronglyMeasurable
      Y.isOpen.measurableSet (μ := volume)
  apply hq.of_le_mul
    ((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable
      (hA.prodMk hq.aestronglyMeasurable))
  filter_upwards [ae_restrict_mem Y.isOpen.measurableSet] with y hy
  exact ((ContinuousLinearMap.adjoint (fderiv ℝ X y)).le_opNorm (q y)).trans
    (mul_le_mul_of_nonneg_right (by simpa only [LinearIsometryEquiv.norm_map] using hXL y hy)
      (norm_nonneg _))

/-- Applying a uniformly bounded derivative field transports L² convergence to zero. -/
lemma tendsto_lpNorm_two_adjoint_fderiv_apply_zero
    {d : ℕ} {Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hX : ContDiffOn ℝ 1 X Y) {L : ℝ}
    (hXL : ∀ y ∈ (Y : Set (EuclideanSpace ℝ (Fin d))), ‖fderiv ℝ X y‖ ≤ L)
    {q : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hq : ∀ n, MemLp (q n) 2 (volume.restrict Y))
    (ht : Filter.Tendsto (fun n => (eLpNorm (q n) 2 (volume.restrict Y)).toReal)
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n => (eLpNorm
      (fun y => (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (q n y)) 2
        (volume.restrict Y)).toReal) Filter.atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _
    (show Filter.Tendsto (fun n => (ENNReal.ofReal L).toReal *
      (eLpNorm (q n) 2 (volume.restrict Y)).toReal) Filter.atTop (𝓝 0) from
      by simpa only [mul_zero] using ht.const_mul (ENNReal.ofReal L).toReal)
  intro n
  have hb : ∀ᵐ y ∂volume.restrict Y,
      ‖(ContinuousLinearMap.adjoint (fderiv ℝ X y)) (q n y)‖ ≤ L * ‖q n y‖ := by
    filter_upwards [ae_restrict_mem Y.isOpen.measurableSet] with y hy
    exact ((ContinuousLinearMap.adjoint (fderiv ℝ X y)).le_opNorm (q n y)).trans
      (mul_le_mul_of_nonneg_right
        (by simpa only [LinearIsometryEquiv.norm_map] using hXL y hy) (norm_nonneg _))
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (memLp_two_adjoint_fderiv_apply (Y := Y) (X := X) (L := L) hX hXL (hq n)).aestronglyMeasurable hb 2
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hq n).eLpNorm_ne_top) he
  simpa only [ENNReal.toReal_mul] using hr

end PaperFormalization.Internal

end
