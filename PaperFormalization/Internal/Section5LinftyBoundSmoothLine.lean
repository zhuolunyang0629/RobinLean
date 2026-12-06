module

public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.NormNum

/-! # The compact-smooth one-dimensional Sobolev endpoint -/

set_option autoImplicit false

public section
open MeasureTheory
open scoped ENNReal NNReal ContDiff
namespace PaperFormalization.Internal
local notation "E" => EuclideanSpace ℝ (Fin 1)

/-- The compact-smooth one-dimensional endpoint, transported by an isometry. -/
theorem section5_linfty_smooth_line_endpoint
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    eLpNorm f ∞ volume ≤ eLpNorm (fderiv ℝ f) 1 volume := by
  let e : ℝ ≃ₗᵢ[ℝ] E := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  have hg : ContDiff ℝ 1 (f ∘ e) := hf.comp e.toContinuousLinearEquiv.contDiff
  have hgc : HasCompactSupport (f ∘ e) := hc.comp_isClosedEmbedding e.toHomeomorph.isClosedEmbedding
  have hb (x : E) : ‖f x‖ₑ ≤ ∫⁻ y, ‖fderiv ℝ f y‖ₑ := by
    calc
      ‖f x‖ₑ = ‖(f ∘ e) (e.symm x)‖ₑ := by simp only [Function.comp_apply, e.apply_symm_apply]
      _ ≤ ∫⁻ y in Set.Iic (e.symm x), ‖deriv (f ∘ e) y‖ₑ :=
        hgc.enorm_le_lintegral_Ici_deriv hg _
      _ ≤ ∫⁻ y, ‖deriv (f ∘ e) y‖ₑ := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ y, ‖fderiv ℝ f (e y)‖ₑ := by
        apply lintegral_mono
        intro y
        change ‖deriv (f ∘ e) y‖ₑ ≤ ‖fderiv ℝ f (e y)‖ₑ
        have he : HasDerivAt (fun z : ℝ => e z) (e 1) y :=
          e.toContinuousLinearEquiv.toContinuousLinearMap.hasDerivAt
        have hd : HasDerivAt (f ∘ e) (fderiv ℝ f (e y) (e 1)) y :=
          (hf.differentiable one_ne_zero (e y)).hasFDerivAt.comp_hasDerivAt y he
        rw [hd.deriv]
        calc
          ‖fderiv ℝ f (e y) (e 1)‖ₑ ≤ ‖fderiv ℝ f (e y)‖ₑ * ‖e 1‖ₑ :=
            ContinuousLinearMap.le_opENorm _ _
          _ = _ := by rw [e.enorm_map]; norm_num
      _ = _ := e.measurePreserving.lintegral_comp (f := fun y : E => ‖fderiv ℝ f y‖ₑ)
        (hf.continuous_fderiv one_ne_zero).enorm.measurable
  rw [eLpNorm_exponent_top hf.continuous.aestronglyMeasurable, eLpNorm_one_eq_lintegral_enorm
    (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_enorm_bound (.of_forall hb)

end PaperFormalization.Internal

end
