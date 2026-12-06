module

public import PaperFormalization.Internal.SegmentEstimatePointwise
public import PaperFormalization.Internal.SegmentEstimateIntegral
import Mathlib.Tactic.FunProp

/-! The smooth segment estimate in restricted L². -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ContDiff

namespace PaperFormalization.Internal

theorem smooth_translate_sub_l2_le
{d : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : MeasurableSet A)
    (a : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ 1 f)
    (_hflp : MemLp f 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))))
    (hgradlp : MemLp (gradient f) 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))))
    (hseg : ∀ x ∈ A, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      x + t • a ∈ (W : Set (EuclideanSpace ℝ (Fin d)))) :
    (∫ x in A, |f (x + a) - f x| ^ 2 ∂volume) ≤
      ‖a‖ ^ 2 * ∫ x in (W : Set (EuclideanSpace ℝ (Fin d))), ‖gradient f x‖ ^ 2 ∂volume := by
  have hgradcont : Continuous (gradient f) := by
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)
  have hR := integral_segment_gradient_le W A hA a (gradient f) hgradcont hgradlp hseg
  have hleftcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => |f (x + a) - f x| ^ 2) := by
    fun_prop
  have hpoint (x : EuclideanSpace ℝ (Fin d)) :
      |f (x + a) - f x| ^ 2 ≤
        ‖a‖ ^ 2 * ∫ t in (0 : ℝ)..1, ‖gradient f (x + t • a)‖ ^ 2 :=
    sq_abs_sub_le_segment_gradient f hf x a
  have hleftint : Integrable (fun x : EuclideanSpace ℝ (Fin d) => |f (x + a) - f x| ^ 2)
      (volume.restrict A) := by
    exact integrable_of_le_of_le hleftcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => sq_nonneg (|f (x + a) - f x|))
      (Filter.Eventually.of_forall hpoint)
      (integrable_zero (α := EuclideanSpace ℝ (Fin d)) (ε' := ℝ)
        (μ := volume.restrict A))
      ((hR.1.integrable).const_mul (‖a‖ ^ 2))
  have hmono :
      (∫ x, |f (x + a) - f x| ^ 2 ∂(volume.restrict A)) ≤
        ∫ x, ‖a‖ ^ 2 * (∫ t in (0 : ℝ)..1, ‖gradient f (x + t • a)‖ ^ 2) ∂(volume.restrict A) :=
    integral_mono_ae hleftint ((hR.1.integrable).const_mul (‖a‖ ^ 2))
      (Filter.Eventually.of_forall hpoint)
  calc
    (∫ x in A, |f (x + a) - f x| ^ 2 ∂volume) =
        ∫ x, |f (x + a) - f x| ^ 2 ∂(volume.restrict A) := rfl
    _ ≤ ∫ x, ‖a‖ ^ 2 * (∫ t in (0 : ℝ)..1, ‖gradient f (x + t • a)‖ ^ 2) ∂(volume.restrict A) := hmono
    _ = ‖a‖ ^ 2 * ∫ x in A, ∫ t in (0 : ℝ)..1, ‖gradient f (x + t • a)‖ ^ 2 ∂volume := by
      rw [integral_const_mul]
    _ ≤ ‖a‖ ^ 2 * ∫ x in (W : Set (EuclideanSpace ℝ (Fin d))), ‖gradient f x‖ ^ 2 ∂volume :=
      mul_le_mul_of_nonneg_left hR.2 (sq_nonneg _)

end PaperFormalization.Internal

end
