module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsWeightedSobolev
public import PaperFormalization.Internal.Section5LinftyBoundSmoothLine
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # Lemma 5.3 for `0 < ε ≤ 1`, `d = 1`: squares and products -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => EuclideanSpace ℝ (Fin 1)

theorem section5_linfty_i01_one_square_derivative
    (v : E → ℝ) (hv : ContDiff ℝ 1 v) (x : E) :
    ‖fderiv ℝ (fun y => v y ^ 2) x‖ = 2 * |v x| * ‖fderiv ℝ v x‖ := by
  rw [fderiv_fun_pow 2 (hv.differentiable_one x), norm_smul]
  norm_num [nsmul_eq_mul, Real.norm_eq_abs, abs_mul]

theorem section5_linfty_i01_one_product_l1
    (f g : E → ℝ) (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun x => f x * g x) 1 volume ≤
      eLpNorm f 2 volume * eLpNorm g 2 volume := by
  exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) hf hg

theorem section5_linfty_i01_one_square_l1
    (v : E → ℝ) (hv : AEStronglyMeasurable v volume) :
    eLpNorm (fun x => v x ^ 2) 1 volume = eLpNorm v 2 volume ^ (2 : ℝ) := by
  have h := eLpNorm_norm_rpow (p := 1) v hv (by norm_num : (0 : ℝ) < 2)
  norm_num only [ENNReal.ofReal_ofNat, one_mul, Real.rpow_two, sq_abs, Real.norm_eq_abs] at h
  exact h

theorem section5_linfty_i01_one_square_endpoint
    (v : E → ℝ) (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    eLpNorm (fun x => v x ^ 2) ∞ volume ≤
      (2 * (eLpNorm v 2 volume * eLpNorm (fderiv ℝ v) 2 volume)) := by
  have hw := hv.pow 2
  have hs := section5_linfty_smooth_line_endpoint (fun x => v x ^ 2) hw
    (hc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))
  apply hs.trans
  calc
    eLpNorm (fderiv ℝ (fun x => v x ^ 2)) 1 volume =
        eLpNorm (fun x => 2 * (|v x| * ‖fderiv ℝ v x‖)) 1 volume := by
      apply eLpNorm_congr_norm_ae (hw.continuous_fderiv one_ne_zero).aestronglyMeasurable
        (continuous_const.mul (hv.continuous.abs.mul (hv.continuous_fderiv one_ne_zero).norm)).aestronglyMeasurable
      filter_upwards with x
      change ‖fderiv ℝ (fun y => v y ^ 2) x‖ =
        ‖(2 : ℝ) * (|v x| * ‖fderiv ℝ v x‖)‖
      rw [section5_linfty_i01_one_square_derivative v hv x,
        Real.norm_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          (mul_nonneg (abs_nonneg _) (norm_nonneg _)))]
      ring
    _ = 2 * eLpNorm (fun x => |v x| * ‖fderiv ℝ v x‖) 1 volume := by
      change eLpNorm ((2 : ℝ) • (fun x => |v x| * ‖fderiv ℝ v x‖)) 1 volume = _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
      norm_num
    _ ≤ 2 * (eLpNorm (fun x => |v x|) 2 volume *
        eLpNorm (fun x => ‖fderiv ℝ v x‖) 2 volume) := by
      gcongr
      exact section5_linfty_i01_one_product_l1 _ _ hv.continuous.abs.aestronglyMeasurable
        (hv.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
    _ = _ := by
      rw [show (fun x => |v x|) = (fun x => ‖v x‖) from rfl,
        eLpNorm_norm v hv.continuous.aestronglyMeasurable,
        eLpNorm_norm (fderiv ℝ v) (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable]

end PaperFormalization.Internal

end
