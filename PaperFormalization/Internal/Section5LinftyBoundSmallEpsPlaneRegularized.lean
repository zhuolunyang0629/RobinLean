module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsPlaneSquare
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # I01 PlaneRegularized -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem section5_linfty_i01_plane_regularized_square
    (v : E → ℝ) (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    (δ : ℝ) (hδ : δ ≠ 0) :
    eLpNorm (fun x => Real.sqrt (‖x‖ ^ 2 + δ ^ 2) * v x ^ 2) 2 volume ≤
      (eLpNormLESNormFDerivOneConst (volume : Measure E) 2 : ℝ≥0∞) *
        (eLpNorm v 2 volume ^ (2 : ℝ) +
          (2 * (eLpNorm v 2 volume * eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume) +
            ENNReal.ofReal |δ| * (2 * (eLpNorm v 2 volume * eLpNorm (fderiv ℝ v) 2 volume)))) := by
  have hv2 := hv.pow 2
  have hr : ContDiff ℝ 1 (fun x : E => Real.sqrt (‖x‖ ^ 2 + δ ^ 2)) :=
    (section5_linfty_regularized_radius_contDiff 2 δ hδ).of_le (by simp)
  have hw := hr.mul hv2
  have hs := eLpNorm_le_eLpNorm_fderiv_one (volume : Measure E) hw
    ((hc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)).mul_left) (p := 2) (by norm_num [NNReal.holderConjugate_iff])
  have hD : eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ (fun y => v y ^ 2) x‖) 1 volume ≤
      2 * (eLpNorm v 2 volume * eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume) := by
    have heq : (fun x => ‖x‖ * ‖fderiv ℝ (fun y => v y ^ 2) x‖) =
        (2 : ℝ) • (fun x => |v x| * (‖x‖ * ‖fderiv ℝ v x‖)) := by
      funext x
      rw [section5_linfty_i01_plane_square_derivative v hv x]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq, eLpNorm_const_smul]
    norm_num only [Real.enorm_eq_ofReal_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    have hh := section5_linfty_i01_plane_product_l1 (fun x => |v x|)
      (fun x => ‖x‖ * ‖fderiv ℝ v x‖) hv.continuous.abs.aestronglyMeasurable (continuous_norm.mul (hv.continuous_fderiv one_ne_zero).norm).aestronglyMeasurable
    rw [show (fun x => |v x|) = (fun x => ‖v x‖) from rfl,
      eLpNorm_norm v hv.continuous.aestronglyMeasurable] at hh
    exact mul_le_mul_right hh _
  have hD0 : eLpNorm (fderiv ℝ (fun y => v y ^ 2)) 1 volume ≤
      2 * (eLpNorm v 2 volume * eLpNorm (fderiv ℝ v) 2 volume) := by
    have heq : eLpNorm (fderiv ℝ (fun y => v y ^ 2)) 1 volume =
        eLpNorm (fun x => (2 : ℝ) * (|v x| * ‖fderiv ℝ v x‖)) 1 volume := by
      apply eLpNorm_congr_norm_ae (hv2.continuous_fderiv one_ne_zero).aestronglyMeasurable
        (continuous_const.mul (hv.continuous.abs.mul (hv.continuous_fderiv one_ne_zero).norm)).aestronglyMeasurable
      filter_upwards with x
      change ‖fderiv ℝ (fun y => v y ^ 2) x‖ =
        ‖(2 : ℝ) * (|v x| * ‖fderiv ℝ v x‖)‖
      rw [section5_linfty_i01_plane_square_derivative v hv x,
        Real.norm_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          (mul_nonneg (abs_nonneg _) (norm_nonneg _)))]
      ring
    rw [heq]
    have hh := section5_linfty_i01_plane_product_l1 (fun x => |v x|)
      (fun x => ‖fderiv ℝ v x‖) hv.continuous.abs.aestronglyMeasurable (hv.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
    rw [show (fun x => |v x|) = (fun x => ‖v x‖) from rfl,
      eLpNorm_norm v hv.continuous.aestronglyMeasurable,
      eLpNorm_norm (fderiv ℝ v) (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable] at hh
    change eLpNorm ((2 : ℝ) • _) 1 volume ≤ _
    rw [eLpNorm_const_smul]
    norm_num only [Real.enorm_eq_ofReal_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hh _
  apply hs.trans
  apply mul_le_mul_right
  calc
    eLpNorm (fderiv ℝ (fun x => Real.sqrt (‖x‖ ^ 2 + δ ^ 2) * v x ^ 2)) 1 volume ≤
        eLpNorm (fun x => |v x ^ 2| + (‖x‖ * ‖fderiv ℝ (fun y => v y ^ 2) x‖ +
          |δ| * ‖fderiv ℝ (fun y => v y ^ 2) x‖)) 1 volume :=
      eLpNorm_mono_real (hw.continuous_fderiv one_ne_zero).aestronglyMeasurable
        (section5_linfty_regularized_product_derivative 2 (fun x => v x ^ 2) hv2 δ hδ)
    _ ≤ eLpNorm (fun x => |v x ^ 2|) 1 volume +
        (eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ (fun y => v y ^ 2) x‖) 1 volume +
          eLpNorm (fun x => |δ| * ‖fderiv ℝ (fun y => v y ^ 2) x‖) 1 volume) := by
      exact (eLpNorm_add_le (by norm_num)).trans
        (add_le_add le_rfl (eLpNorm_add_le (by norm_num)))
    _ = eLpNorm v 2 volume ^ (2 : ℝ) +
        (eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ (fun y => v y ^ 2) x‖) 1 volume +
          ENNReal.ofReal |δ| * eLpNorm (fderiv ℝ (fun y => v y ^ 2)) 1 volume) := by
      rw [show (fun x => |v x ^ 2|) = (fun x => v x ^ 2) from funext (fun x => abs_of_nonneg (sq_nonneg _)),
        section5_linfty_i01_plane_square_l1 v hv.continuous.aestronglyMeasurable]
      congr 2
      change eLpNorm (|δ| • _) 1 volume = _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_abs,
        eLpNorm_norm _ (hv2.continuous_fderiv one_ne_zero).aestronglyMeasurable]
    _ ≤ _ := add_le_add le_rfl (add_le_add hD (mul_le_mul_right hD0 _))

end PaperFormalization.Internal

end
