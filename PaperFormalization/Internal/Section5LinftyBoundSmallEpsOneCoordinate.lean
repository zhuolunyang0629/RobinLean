module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsOneSquare
public import PaperFormalization.Internal.Section5HomogeneousRepLowDimPrimitive
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # One-dimensional I01: OneCoordinate -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => EuclideanSpace ℝ (Fin 1)

theorem section5_linfty_i01_one_coordinate_square_endpoint
    (v : E → ℝ) (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    eLpNorm (fun x => section5_a01_line.symm x * v x ^ 2) ∞ volume ≤
      eLpNorm v 2 volume ^ (2 : ℝ) +
        2 * (eLpNorm v 2 volume *
          eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume) := by
  let c : E →L[ℝ] ℝ := section5_a01_line.symm.toLinearIsometry.toContinuousLinearMap
  have hc1 : ContDiff ℝ 1 c := c.contDiff
  have hw : ContDiff ℝ 1 (fun x => c x * v x ^ 2) := hc1.mul (hv.pow 2)
  have hs := section5_linfty_smooth_line_endpoint (fun x => c x * v x ^ 2) hw
    ((hc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)).mul_left)
  apply hs.trans
  have hder (x : E) : ‖fderiv ℝ (fun y => c y * v y ^ 2) x‖ ≤
      v x ^ 2 + 2 * (|v x| * (‖x‖ * ‖fderiv ℝ v x‖)) := by
    rw [fderiv_fun_mul (hc1.differentiable_one x) ((hv.pow 2).differentiable_one x)]
    calc
      _ ≤ ‖c x • fderiv ℝ (fun y => v y ^ 2) x‖ + ‖v x ^ 2 • fderiv ℝ c x‖ := norm_add_le _ _
      _ = _ := by
        rw [norm_smul, norm_smul, c.fderiv, section5_linfty_i01_one_square_derivative v hv x]
        have hcn : ‖c‖ = 1 := section5_a01_line.symm.toLinearIsometry.norm_toContinuousLinearMap
        have hcx : ‖c x‖ = ‖x‖ := section5_a01_line.symm.norm_map x
        rw [hcn, hcx, Real.norm_of_nonneg (sq_nonneg _)]
        ring
  calc
    eLpNorm (fderiv ℝ (fun x => c x * v x ^ 2)) 1 volume ≤
        eLpNorm (fun x => v x ^ 2 + 2 * (|v x| * (‖x‖ * ‖fderiv ℝ v x‖))) 1 volume :=
      eLpNorm_mono_real (hw.continuous_fderiv one_ne_zero).aestronglyMeasurable hder
    _ ≤ eLpNorm (fun x => v x ^ 2) 1 volume +
        eLpNorm (fun x => 2 * (|v x| * (‖x‖ * ‖fderiv ℝ v x‖))) 1 volume :=
      eLpNorm_add_le (by norm_num)
    _ = eLpNorm v 2 volume ^ (2 : ℝ) +
        2 * eLpNorm (fun x => |v x| * (‖x‖ * ‖fderiv ℝ v x‖)) 1 volume := by
      rw [section5_linfty_i01_one_square_l1 v hv.continuous.aestronglyMeasurable]
      congr 1
      change eLpNorm ((2 : ℝ) • (fun x => |v x| * (‖x‖ * ‖fderiv ℝ v x‖))) 1 volume = _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
      norm_num
    _ ≤ _ := by
      have hh := section5_linfty_i01_one_product_l1 (fun x => |v x|)
        (fun x => ‖x‖ * ‖fderiv ℝ v x‖) hv.continuous.abs.aestronglyMeasurable
        (continuous_norm.mul (hv.continuous_fderiv one_ne_zero).norm).aestronglyMeasurable
      rw [show (fun x => |v x|) = (fun x => ‖v x‖) from rfl,
        eLpNorm_norm v hv.continuous.aestronglyMeasurable] at hh
      exact add_le_add le_rfl (mul_le_mul' le_rfl hh)

end PaperFormalization.Internal

end
