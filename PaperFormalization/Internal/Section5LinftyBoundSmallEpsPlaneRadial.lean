module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsPlaneRegularized
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # Lemma 5.3 for `0 < ε ≤ 1`: radial estimates in the plane -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem section5_linfty_i01_plane_radial_square
    (v : E → ℝ) (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    eLpNorm (fun x => ‖x‖ * v x ^ 2) 2 volume ≤
      (eLpNormLESNormFDerivOneConst (volume : Measure E) 2 : ℝ≥0∞) *
        (eLpNorm v 2 volume ^ (2 : ℝ) +
          2 * (eLpNorm v 2 volume * eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume)) := by
  have hD : MemLp (fderiv ℝ v) 2 volume :=
    (hv.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have hV : MemLp v 2 volume := hv.continuous.memLp_of_hasCompactSupport hc
  have hfinite : 2 * (eLpNorm v 2 volume * eLpNorm (fderiv ℝ v) 2 volume) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hV.eLpNorm_ne_top hD.eLpNorm_ne_top)
  have herror : Tendsto (fun δ : ℝ => ENNReal.ofReal |δ| *
      (2 * (eLpNorm v 2 volume * eLpNorm (fderiv ℝ v) 2 volume))) (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero, ENNReal.ofReal_zero, zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (continuous_abs.tendsto (0 : ℝ)))
        (Or.inr hfinite)
  have hright : Tendsto (fun δ : ℝ =>
      (eLpNormLESNormFDerivOneConst (volume : Measure E) 2 : ℝ≥0∞) *
        (eLpNorm v 2 volume ^ (2 : ℝ) +
          (2 * (eLpNorm v 2 volume * eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume) +
            ENNReal.ofReal |δ| * (2 * (eLpNorm v 2 volume * eLpNorm (fderiv ℝ v) 2 volume)))))
      (𝓝 0) (𝓝 ((eLpNormLESNormFDerivOneConst (volume : Measure E) 2 : ℝ≥0∞) *
        (eLpNorm v 2 volume ^ (2 : ℝ) +
          (2 * (eLpNorm v 2 volume * eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume) + 0)))) :=
    ENNReal.Tendsto.const_mul
    (tendsto_const_nhds.add (tendsto_const_nhds.add herror))
    (Or.inr (ENNReal.coe_ne_top (r := eLpNormLESNormFDerivOneConst (volume : Measure E) 2)))
  simp only [add_zero] at hright
  have hleft := section5_linfty_regularization_tendsto_eLpNorm 2 (fun x => v x ^ 2)
    (hv.continuous.pow 2) (hc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)) 2 (by norm_num)
  apply le_of_tendsto_of_tendsto (hleft.mono_left nhdsWithin_le_nhds)
    (hright.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact section5_linfty_i01_plane_regularized_square v hv hc δ (ne_of_gt hδ)

theorem section5_linfty_i01_plane_smooth_radial_square
    (v : E → ℝ) (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    eLpNorm (fun x => ‖x‖ * v x ^ 2) 2 volume ≤
      (8 * eLpNormLESNormFDerivOneConst (volume : Measure E) 2 : ℝ≥0∞) *
        eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume ^ (2 : ℝ) := by
  have hh := section5_linfty_smooth_hardy_eLpNorm 2 (by norm_num) v hv hc
  have hs := section5_linfty_i01_plane_radial_square v hv hc
  apply hs.trans
  calc
    _ ≤ (eLpNormLESNormFDerivOneConst (volume : Measure E) 2 : ℝ≥0∞) *
        ((2 * eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume) ^ (2 : ℝ) +
          2 * ((2 * eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume) *
            eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume)) := by
      gcongr
    _ = _ := by simp only [ENNReal.rpow_two]; ring

end PaperFormalization.Internal

end
