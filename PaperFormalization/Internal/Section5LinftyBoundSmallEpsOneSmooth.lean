module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsOneCoordinate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

/-! # Lemma 5.3 for `0 < ε ≤ 1`, `d = 1`: smooth weighted integrals -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => EuclideanSpace ℝ (Fin 1)

theorem section5_linfty_i01_one_product_integral
    (f v : E → ℝ) (hf : AEStronglyMeasurable f volume)
    (hv : AEStronglyMeasurable v volume) :
    (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * ‖v x‖ₑ ^ (2 : ℝ)) ≤
      eLpNorm f ∞ volume ^ (2 : ℝ) * eLpNorm v 2 volume ^ (2 : ℝ) := by
  have hb : ∀ᵐ x ∂volume, ‖f x‖ₑ ≤ eLpNorm f ∞ volume := by
    rw [eLpNorm_exponent_top hf]
    exact ae_le_eLpNormEssSup
  calc
    _ ≤ ∫⁻ x, eLpNorm f ∞ volume ^ (2 : ℝ) * ‖v x‖ₑ ^ (2 : ℝ) := by
      apply lintegral_mono_ae
      filter_upwards [hb] with x hx
      exact mul_le_mul' (ENNReal.rpow_le_rpow hx (by norm_num)) le_rfl
    _ = _ := by
      rw [lintegral_const_mul'' _ (hv.enorm.pow_const (2 : ℝ))]
      congr 1
      simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat] using
        (eLpNorm_nnreal_pow_eq_lintegral (by norm_num : (2 : ℝ≥0) ≠ 0) hv).symm

theorem section5_linfty_i01_one_smooth_weighted_integral :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (ε : ℝ), 0 ≤ ε → ∀ (v : E → ℝ),
      ContDiff ℝ 1 v → HasCompactSupport v →
      (∫⁻ x, ENNReal.ofReal (ε + ‖x‖ ^ 2) * ‖v x‖ₑ ^ (6 : ℝ)) ≤
        C * (∫⁻ x, ENNReal.ofReal (ε + ‖x‖ ^ 2) *
          ‖gradient v x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ) := by
  refine ⟨320, by norm_num, ?_⟩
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
    have he := section5_linfty_i01_lintegral_energy_split 1 volume ε hε (gradient v)
      hgcont.aestronglyMeasurable
    have hDnorm : eLpNorm (gradient v) 2 volume = D :=
      eLpNorm_congr_norm_ae hgcont.aestronglyMeasurable
        (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable (.of_forall hgrad)
    have hWnorm : eLpNorm (fun x => ‖x‖ * ‖gradient v x‖) 2 volume = W := by
      apply eLpNorm_congr_ae
      filter_upwards with x
      rw [hgrad]
    simpa only [hDnorm, hWnorm] using he
  have hplain : (∫⁻ x, ‖v x‖ₑ ^ (6 : ℝ)) ≤
      (2 * (U * D)) ^ (2 : ℝ) * U ^ (2 : ℝ) := by
    have hh := section5_linfty_i01_one_product_integral (fun x => v x ^ 2) v
      (hv.continuous.pow 2).aestronglyMeasurable hv.continuous.aestronglyMeasurable
    have heq : (∫⁻ x, ‖v x ^ 2‖ₑ ^ (2 : ℝ) * ‖v x‖ₑ ^ (2 : ℝ)) =
        ∫⁻ x, ‖v x‖ₑ ^ (6 : ℝ) := by
      apply lintegral_congr
      intro x
      rw [enorm_pow]
      norm_num only [ENNReal.rpow_ofNat]
      ring
    rw [heq] at hh
    exact hh.trans (mul_le_mul' (ENNReal.rpow_le_rpow
      (section5_linfty_i01_one_square_endpoint v hv hc) (by norm_num)) le_rfl)
  have hrad : (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) * ‖v x‖ₑ ^ (6 : ℝ)) ≤
      (U ^ (2 : ℝ) + 2 * (U * W)) ^ (2 : ℝ) * U ^ (2 : ℝ) := by
    have hh := section5_linfty_i01_one_product_integral
      (fun x => section5_a01_line.symm x * v x ^ 2) v
      (section5_a01_line.symm.continuous.mul (hv.continuous.pow 2)).aestronglyMeasurable
      hv.continuous.aestronglyMeasurable
    have heq : (∫⁻ x, ‖section5_a01_line.symm x * v x ^ 2‖ₑ ^ (2 : ℝ) * ‖v x‖ₑ ^ (2 : ℝ)) =
        ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) * ‖v x‖ₑ ^ (6 : ℝ) := by
      apply lintegral_congr
      intro x
      rw [enorm_mul, section5_a01_line.symm.enorm_map, enorm_pow]
      norm_num only [ENNReal.rpow_ofNat]
      ring
    rw [heq] at hh
    exact hh.trans (mul_le_mul' (ENNReal.rpow_le_rpow
      (section5_linfty_i01_one_coordinate_square_endpoint v hv hc) (by norm_num)) le_rfl)
  have hh : U ≤ 2 * W := section5_linfty_smooth_hardy_eLpNorm 1 (by norm_num) v hv hc
  have hW : W ^ (2 : ℝ) ≤ e := le_add_of_nonneg_left (by positivity)
  have hD : ENNReal.ofReal ε * D ^ (2 : ℝ) ≤ e := le_add_of_nonneg_right (by positivity)
  have hfirst : ENNReal.ofReal ε * (∫⁻ x, ‖v x‖ₑ ^ (6 : ℝ)) ≤ 64 * e ^ (3 : ℝ) := by
    calc
      _ ≤ ENNReal.ofReal ε * ((2 * (U * D)) ^ (2 : ℝ) * U ^ (2 : ℝ)) :=
        mul_le_mul' le_rfl hplain
      _ ≤ ENNReal.ofReal ε * ((2 * ((2 * W) * D)) ^ (2 : ℝ) * (2 * W) ^ (2 : ℝ)) := by
        gcongr
      _ = 64 * (ENNReal.ofReal ε * D ^ (2 : ℝ)) * W ^ (2 : ℝ) * W ^ (2 : ℝ) := by
        norm_num only [ENNReal.rpow_ofNat]
        ring
      _ ≤ 64 * e * e * e := by gcongr
      _ = _ := by norm_num only [ENNReal.rpow_ofNat]; ring
  have hsecond : (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) * ‖v x‖ₑ ^ (6 : ℝ)) ≤ 256 * e ^ (3 : ℝ) := by
    calc
      _ ≤ (U ^ (2 : ℝ) + 2 * (U * W)) ^ (2 : ℝ) * U ^ (2 : ℝ) := hrad
      _ ≤ ((2 * W) ^ (2 : ℝ) + 2 * ((2 * W) * W)) ^ (2 : ℝ) * (2 * W) ^ (2 : ℝ) := by
        gcongr
      _ = 256 * W ^ (2 : ℝ) * W ^ (2 : ℝ) * W ^ (2 : ℝ) := by
        norm_num only [ENNReal.rpow_ofNat]
        ring
      _ ≤ 256 * e * e * e := by gcongr
      _ = _ := by norm_num only [ENNReal.rpow_ofNat]; ring
  rw [hE, section5_linfty_i01_lintegral_weight_split 1 volume ε hε _
    (hv.continuous.aestronglyMeasurable.enorm.pow_const _)]
  calc
    _ ≤ 64 * e ^ (3 : ℝ) + 256 * e ^ (3 : ℝ) := add_le_add hfirst hsecond
    _ = (320 : ℝ≥0) * e ^ (3 : ℝ) := by norm_num only [ENNReal.coe_ofNat]; ring

theorem section5_linfty_i01_one_smooth_weighted_sobolev :
    ∃ S : ℝ≥0, 0 < S ∧ ∀ (ε : ℝ), 0 ≤ ε → ∀ (v : E → ℝ),
      ContDiff ℝ 1 v → HasCompactSupport v →
      let ν := volume.withDensity (fun x : E => ENNReal.ofReal (ε + ‖x‖ ^ 2))
      eLpNorm v 6 ν ≤ S * eLpNorm (gradient v) 2 ν := by
  exact section5_linfty_i01_one_smooth_weighted_integral.elim fun C hC => by
    refine ⟨C ^ (1 / 6 : ℝ), NNReal.rpow_pos hC.1, ?_⟩
    intro ε hε v hv hc ν
    have hdens : Measurable (fun x : E => ENNReal.ofReal (ε + ‖x‖ ^ 2)) := by fun_prop
    have huf : AEStronglyMeasurable v ν := hv.continuous.aestronglyMeasurable.mono_ac
      (withDensity_absolutelyContinuous _ _)
    have hug : AEStronglyMeasurable (gradient v) ν :=
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp (hv.continuous_fderiv one_ne_zero)).aestronglyMeasurable.mono_ac
        (withDensity_absolutelyContinuous _ _)
    have hp := ENNReal.rpow_le_rpow (hC.2 ε hε v hv hc) (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul] at hp
    norm_num only [show (3 : ℝ) * (1 / 6) = 1 / 2 by norm_num] at hp
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (6 : ℝ≥0∞) ≠ 0)
      (by norm_num : (6 : ℝ≥0∞) ≠ ⊤) huf,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hug,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
    dsimp only [ν]
    rw [lintegral_withDensity_eq_lintegral_mul₀ (μ := volume) hdens.aemeasurable
      (hv.continuous.aestronglyMeasurable.enorm.pow_const (6 : ℝ)),
      lintegral_withDensity_eq_lintegral_mul₀ (μ := volume)
        (g := fun x => ‖gradient v x‖ₑ ^ (2 : ℝ)) hdens.aemeasurable
        (((InnerProductSpace.toDual ℝ E).symm.continuous.comp (hv.continuous_fderiv one_ne_zero)).aestronglyMeasurable.enorm.pow_const (2 : ℝ)),
      ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    exact hp

end PaperFormalization.Internal

end
