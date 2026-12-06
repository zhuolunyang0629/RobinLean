module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsPlaneRadial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

/-! # I01 PlaneSmooth -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem section5_linfty_i01_plane_smooth_weighted_integral :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (ε : ℝ), 0 ≤ ε → ∀ (v : E → ℝ),
      ContDiff ℝ 1 v → HasCompactSupport v →
      (∫⁻ x, ENNReal.ofReal (ε + ‖x‖ ^ 2) * ‖v x‖ₑ ^ (4 : ℝ)) ≤
        C * (∫⁻ x, ENNReal.ofReal (ε + ‖x‖ ^ 2) *
          ‖gradient v x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ) := by
  let S := eLpNormLESNormFDerivOneConst (volume : Measure E) 2
  refine ⟨80 * S ^ (2 : ℝ) + 1, by positivity, ?_⟩
  intro ε hε v hv hc
  let U := eLpNorm v 2 volume
  let D := eLpNorm (fderiv ℝ v) 2 volume
  let W := eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume
  let e := ENNReal.ofReal ε * D ^ (2 : ℝ) + W ^ (2 : ℝ)
  have hgcont : Continuous (gradient v) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hv.continuous_fderiv one_ne_zero)
  have hgrad (x : E) : ‖gradient v x‖ = ‖fderiv ℝ v x‖ :=
    (InnerProductSpace.toDual ℝ E).symm.norm_map _
  have hE : (∫⁻ x, ENNReal.ofReal (ε + ‖x‖ ^ 2) * ‖gradient v x‖ₑ ^ (2 : ℝ)) = e := by
    have he := section5_linfty_i01_lintegral_energy_split 2 volume ε hε (gradient v)
      hgcont.aestronglyMeasurable
    have hDnorm : eLpNorm (gradient v) 2 volume = D :=
      eLpNorm_congr_norm_ae hgcont.aestronglyMeasurable
        (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable (.of_forall hgrad)
    have hWnorm : eLpNorm (fun x => ‖x‖ * ‖gradient v x‖) 2 volume = W := by
      apply eLpNorm_congr_ae
      filter_upwards with x
      rw [hgrad]
    simpa only [hDnorm, hWnorm] using he
  have hpow (f : E → ℝ) (hf : AEStronglyMeasurable f volume) :
      eLpNorm f 2 volume ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) := by
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat] using
      eLpNorm_nnreal_pow_eq_lintegral (by norm_num : (2 : ℝ≥0) ≠ 0) hf
  have hplain : (∫⁻ x, ‖v x‖ₑ ^ (4 : ℝ)) =
      eLpNorm (fun x => v x ^ 2) 2 volume ^ (2 : ℝ) := by
    rw [hpow (fun x => v x ^ 2) (hv.continuous.pow 2).aestronglyMeasurable]
    apply lintegral_congr
    intro x
    rw [enorm_pow]
    norm_num only [ENNReal.rpow_two, ENNReal.rpow_ofNat]
    ring
  have hrad : (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) * ‖v x‖ₑ ^ (4 : ℝ)) =
      eLpNorm (fun x => ‖x‖ * v x ^ 2) 2 volume ^ (2 : ℝ) := by
    rw [hpow (fun x => ‖x‖ * v x ^ 2) (continuous_norm.mul (hv.continuous.pow 2)).aestronglyMeasurable]
    apply lintegral_congr
    intro x
    rw [enorm_mul, enorm_norm, enorm_pow]
    norm_num only [ENNReal.rpow_two, ENNReal.rpow_ofNat]
    ring
  have hh : U ≤ 2 * W := section5_linfty_smooth_hardy_eLpNorm 2 (by norm_num) v hv hc
  have hs : eLpNorm (fun x => v x ^ 2) 2 volume ≤ (S : ℝ≥0∞) * (2 * (U * D)) :=
    section5_linfty_i01_plane_square_gns v hv hc
  have hs' : eLpNorm (fun x => v x ^ 2) 2 volume ≤ (S : ℝ≥0∞) * (2 * ((2 * W) * D)) :=
    hs.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hh le_rfl)))
  have hr : eLpNorm (fun x => ‖x‖ * v x ^ 2) 2 volume ≤ (8 * (S : ℝ≥0∞)) * W ^ (2 : ℝ) :=
    section5_linfty_i01_plane_smooth_radial_square v hv hc
  have hW : W ^ (2 : ℝ) ≤ e := le_add_of_nonneg_left (by positivity)
  have hD : ENNReal.ofReal ε * D ^ (2 : ℝ) ≤ e := le_add_of_nonneg_right (by positivity)
  rw [hE, section5_linfty_i01_lintegral_weight_split 2 volume ε hε _
    (hv.continuous.aestronglyMeasurable.enorm.pow_const _), hplain, hrad]
  have hfirst : ENNReal.ofReal ε * eLpNorm (fun x => v x ^ 2) 2 volume ^ (2 : ℝ) ≤
      16 * (S : ℝ≥0∞) ^ (2 : ℝ) * e ^ (2 : ℝ) := by
    calc
      _ ≤ ENNReal.ofReal ε * ((S : ℝ≥0∞) * (2 * ((2 * W) * D))) ^ (2 : ℝ) :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hs' (by norm_num))
      _ = 16 * (S : ℝ≥0∞) ^ (2 : ℝ) * (ENNReal.ofReal ε * D ^ (2 : ℝ)) * W ^ (2 : ℝ) := by
        simp only [ENNReal.rpow_two]
        ring
      _ ≤ 16 * (S : ℝ≥0∞) ^ (2 : ℝ) * e * e := by gcongr
      _ = _ := by simp only [ENNReal.rpow_two]; ring
  have hsecond : eLpNorm (fun x => ‖x‖ * v x ^ 2) 2 volume ^ (2 : ℝ) ≤
      64 * (S : ℝ≥0∞) ^ (2 : ℝ) * e ^ (2 : ℝ) := by
    calc
      _ ≤ ((8 * (S : ℝ≥0∞)) * W ^ (2 : ℝ)) ^ (2 : ℝ) := by gcongr
      _ = 64 * (S : ℝ≥0∞) ^ (2 : ℝ) * (W ^ (2 : ℝ)) ^ (2 : ℝ) := by
        simp only [ENNReal.rpow_two]
        ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ 16 * (S : ℝ≥0∞) ^ (2 : ℝ) * e ^ (2 : ℝ) +
        64 * (S : ℝ≥0∞) ^ (2 : ℝ) * e ^ (2 : ℝ) := add_le_add hfirst hsecond
    _ = (80 * (S : ℝ≥0∞) ^ (2 : ℝ)) * e ^ (2 : ℝ) := by ring
    _ ≤ ((80 * S ^ (2 : ℝ) + 1 : ℝ≥0) : ℝ≥0∞) * e ^ (2 : ℝ) := by
      rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
      norm_num only [ENNReal.coe_ofNat, ENNReal.coe_one]
      gcongr
      exact le_add_of_nonneg_right zero_le_one

theorem section5_linfty_i01_plane_smooth_weighted_sobolev :
    ∃ S : ℝ≥0, 0 < S ∧ ∀ (ε : ℝ), 0 ≤ ε → ∀ (v : E → ℝ),
      ContDiff ℝ 1 v → HasCompactSupport v →
      let ν := volume.withDensity (fun x : E => ENNReal.ofReal (ε + ‖x‖ ^ 2))
      eLpNorm v 4 ν ≤ S * eLpNorm (gradient v) 2 ν := by
  exact section5_linfty_i01_plane_smooth_weighted_integral.elim fun C hC => by
    refine ⟨C ^ (1 / 4 : ℝ), NNReal.rpow_pos hC.1, ?_⟩
    intro ε hε v hv hc ν
    have hdens : Measurable (fun x : E => ENNReal.ofReal (ε + ‖x‖ ^ 2)) := by fun_prop
    have huf : AEStronglyMeasurable v ν := hv.continuous.aestronglyMeasurable.mono_ac
      (withDensity_absolutelyContinuous _ _)
    have hug : AEStronglyMeasurable (gradient v) ν :=
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp (hv.continuous_fderiv one_ne_zero)).aestronglyMeasurable.mono_ac
        (withDensity_absolutelyContinuous _ _)
    have hp := ENNReal.rpow_le_rpow (hC.2 ε hε v hv hc) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul] at hp
    norm_num only [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at hp
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      (by norm_num : (4 : ℝ≥0∞) ≠ ⊤) huf,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hug,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
    dsimp only [ν]
    rw [lintegral_withDensity_eq_lintegral_mul₀ (μ := volume) hdens.aemeasurable
      (hv.continuous.aestronglyMeasurable.enorm.pow_const (4 : ℝ)),
      lintegral_withDensity_eq_lintegral_mul₀ (μ := volume)
        (g := fun x => ‖gradient v x‖ₑ ^ (2 : ℝ)) hdens.aemeasurable
        (((InnerProductSpace.toDual ℝ E).symm.continuous.comp (hv.continuous_fderiv one_ne_zero)).aestronglyMeasurable.enorm.pow_const (2 : ℝ)),
      ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact hp

end PaperFormalization.Internal

end
