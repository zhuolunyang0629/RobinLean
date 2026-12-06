module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

@[expose] public section

open scoped ContDiff

namespace PaperFormalization.Internal

variable {d : ℕ}

/-- Mean value inequality for a `C²` function on a ball: `h` and `fderiv h` are Lipschitz with the
sup-norm bounds of the first and second derivatives. -/
theorem section5_aff_mvt (R M : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : ContDiffOn ℝ 2 h (Metric.ball 0 R))
    (hM1 : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ h t‖ ≤ M)
    (hM2 : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ (fderiv ℝ h) t‖ ≤ M) :
    (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      |h t - h t'| ≤ M * ‖t - t'‖) ∧
    (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖fderiv ℝ h t - fderiv ℝ h t'‖ ≤ M * ‖t - t'‖) := by
  have hopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := Metric.isOpen_ball
  have hconv : Convex ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := convex_ball 0 R
  have hdiff : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, DifferentiableAt ℝ h t := fun t ht =>
    (hC.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds ht)
  have hC1 : ContDiffOn ℝ 1 (fderiv ℝ h) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
    hC.fderiv_of_isOpen hopen (by norm_num)
  have hdiff1 : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      DifferentiableAt ℝ (fderiv ℝ h) t := fun t ht =>
    (hC1.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds ht)
  refine ⟨fun t ht t' ht' => ?_, fun t ht t' ht' => ?_⟩
  · have := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hM1 ht' ht
    rw [← Real.norm_eq_abs, norm_sub_rev, norm_sub_rev t t']
    simpa [norm_sub_rev] using this
  · have := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff1 hM2 ht' ht
    rw [norm_sub_rev, norm_sub_rev t t']
    simpa [norm_sub_rev] using this

end PaperFormalization.Internal

end
