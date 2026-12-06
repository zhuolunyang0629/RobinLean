module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsRadialSobolev
public import PaperFormalization.Internal.Section5LinftyBoundH10Sobolev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! # Lemma 5.3 for `0 < ε ≤ 1`: weighted Sobolev inequality -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- Split the full diffusion density into its constant and radial terms. -/
theorem section5_linfty_i01_lintegral_weight_split
    (d : ℕ) (m : Measure (E d)) (ε : ℝ) (hε : 0 ≤ ε)
    (f : E d → ℝ≥0∞) (hf : AEMeasurable f m) :
    (∫⁻ x, ENNReal.ofReal (ε + ‖x‖ ^ 2) * f x ∂m) =
      ENNReal.ofReal ε * (∫⁻ x, f x ∂m) +
        ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) * f x ∂m := by
  have hw (x : E d) : ENNReal.ofReal (ε + ‖x‖ ^ 2) =
      ENNReal.ofReal ε + ‖x‖ₑ ^ (2 : ℝ) := by
    rw [ENNReal.ofReal_add hε (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg x),
      ← Real.enorm_of_nonneg (norm_nonneg x), enorm_norm, ENNReal.rpow_two]
  simp_rw [hw, add_mul]
  have hcf : AEMeasurable (fun x => ENNReal.ofReal ε * f x) m := aemeasurable_const.mul hf
  rw [lintegral_add_left' hcf, lintegral_const_mul'' _ hf]

/-- The two summands of the diffusion energy are the squared ordinary and
radial L2 gradient norms. -/
theorem section5_linfty_i01_lintegral_energy_split
    (d : ℕ) (m : Measure (E d)) (ε : ℝ) (hε : 0 ≤ ε)
    (g : E d → E d) (hg : AEStronglyMeasurable g m) :
    (∫⁻ x, ENNReal.ofReal (ε + ‖x‖ ^ 2) * ‖g x‖ₑ ^ (2 : ℝ) ∂m) =
      ENNReal.ofReal ε * eLpNorm g 2 m ^ (2 : ℝ) +
        eLpNorm (fun x => ‖x‖ * ‖g x‖) 2 m ^ (2 : ℝ) := by
  rw [section5_linfty_i01_lintegral_weight_split d m ε hε _ (hg.enorm.pow_const _)]
  have hnorm (f : E d → E d) (hf : AEStronglyMeasurable f m) :
      eLpNorm f 2 m ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂m := by
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat] using
      eLpNorm_nnreal_pow_eq_lintegral (by norm_num : (2 : ℝ≥0) ≠ 0) hf
  rw [hnorm g hg]
  congr 1
  have hprod : AEStronglyMeasurable (fun x => ‖x‖ * ‖g x‖) m :=
    measurable_norm.aestronglyMeasurable.mul hg.norm
  have hscalar : eLpNorm (fun x => ‖x‖ * ‖g x‖) 2 m ^ (2 : ℝ) =
      ∫⁻ x, ‖‖x‖ * ‖g x‖‖ₑ ^ (2 : ℝ) ∂m := by
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat] using
      eLpNorm_nnreal_pow_eq_lintegral (by norm_num : (2 : ℝ≥0) ≠ 0)
        hprod
  rw [hscalar]
  apply lintegral_congr
  intro x
  rw [enorm_mul, enorm_norm, enorm_norm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

/-- The full small-epsilon Sobolev inequality on the actual H10 closure.
The constant is dimension-only; in fact this estimate holds for all ε>=0. -/
theorem section5_linfty_i01_h10_weighted_sobolev_integral
    (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (ε : ℝ), 0 ≤ ε →
      ∀ u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      (∫⁻ x, ENNReal.ofReal (ε + ‖x‖ ^ 2) * ‖u.val.fst x‖ₑ ^ (2 + 4 / (d : ℝ))
        ∂volume.restrict (Metric.ball 0 1)) ≤
      C * (∫⁻ x, ENNReal.ofReal (ε + ‖x‖ ^ 2) * ‖u.val.snd x‖ₑ ^ (2 : ℝ)
        ∂volume.restrict (Metric.ball 0 1)) ^ (1 + 2 / (d : ℝ)) := by
  obtain ⟨R, hR, hradial⟩ := section5_linfty_i01_h10_radial_sobolev d hd
  let S := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (E d)) 2
  let K : ℝ≥0 := S ^ (2 : ℝ) * (2 : ℝ≥0) ^ (4 / (d : ℝ))
  refine ⟨K + R, add_pos_of_nonneg_of_pos (by positivity) hR, ?_⟩
  intro ε hε u hu
  let m := volume.restrict (Metric.ball (0 : E d) 1)
  let U := eLpNorm u.val.snd 2 m
  let W := eLpNorm (fun x => ‖x‖ * ‖u.val.snd x‖) 2 m
  let e := ENNReal.ofReal ε * U ^ (2 : ℝ) + W ^ (2 : ℝ)
  have he := section5_linfty_i01_lintegral_energy_split d m ε hε u.val.snd
    (Lp.aestronglyMeasurable _)
  change _ = e at he
  rw [he, section5_linfty_i01_lintegral_weight_split d m ε hε _
    ((Lp.aestronglyMeasurable u.val.fst).enorm.pow_const _)]
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hα : 0 ≤ 4 / (d : ℝ) := by positivity
  have hβ : 0 ≤ 2 / (d : ℝ) := by positivity
  have hcrit := section5_linfty_h10_sobolev d hd ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u hu
  have hhardy := section5_linfty_i01_h10_hardy_norm d (by omega) u hu
  have hh := section5_linfty_i01_weighted_holder m d hd (fun _ => (1 : ℝ)) u.val.fst
    aestronglyMeasurable_const (Lp.aestronglyMeasurable _)
  simp only [enorm_one, ENNReal.one_rpow, one_mul] at hh
  have hraw : (∫⁻ x, ‖u.val.fst x‖ₑ ^ (2 + 4 / (d : ℝ)) ∂m) ≤
      ((S : ℝ≥0∞) * U) ^ (2 : ℝ) * ((2 : ℝ≥0∞) * W) ^ (4 / (d : ℝ)) :=
    hh.trans (mul_le_mul' (ENNReal.rpow_le_rpow hcrit (by norm_num))
      (ENNReal.rpow_le_rpow hhardy hα))
  have hW : W ^ (2 : ℝ) ≤ e := le_add_of_nonneg_left (by positivity)
  have hU : ENNReal.ofReal ε * U ^ (2 : ℝ) ≤ e := le_add_of_nonneg_right (by positivity)
  have hexp : 2 * (2 / (d : ℝ)) = 4 / (d : ℝ) := by ring
  have hexp' : 2 * (1 + 2 / (d : ℝ)) = 2 + 4 / (d : ℝ) := by ring
  have hfirst : ENNReal.ofReal ε * (∫⁻ x, ‖u.val.fst x‖ₑ ^ (2 + 4 / (d : ℝ)) ∂m) ≤
      (K : ℝ≥0∞) * e ^ (1 + 2 / (d : ℝ)) := by
    calc
      _ ≤ ENNReal.ofReal ε *
          (((S : ℝ≥0∞) * U) ^ (2 : ℝ) * ((2 : ℝ≥0∞) * W) ^ (4 / (d : ℝ))) :=
        mul_le_mul' le_rfl hraw
      _ = (K : ℝ≥0∞) * (ENNReal.ofReal ε * U ^ (2 : ℝ)) *
          (W ^ (2 : ℝ)) ^ (2 / (d : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ hα, ← ENNReal.rpow_mul, hexp]
        simp only [K, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.coe_rpow_of_nonneg _ hα, ENNReal.coe_ofNat]
        ring
      _ ≤ (K : ℝ≥0∞) * e * e ^ (2 / (d : ℝ)) :=
        mul_le_mul' (mul_le_mul' le_rfl hU) (ENNReal.rpow_le_rpow hW hβ)
      _ = _ := by rw [ENNReal.rpow_add_of_nonneg _ _ (by norm_num) hβ, ENNReal.rpow_one, mul_assoc]
  have hsecond : (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) * ‖u.val.fst x‖ₑ ^ (2 + 4 / (d : ℝ)) ∂m) ≤
      (R : ℝ≥0∞) * e ^ (1 + 2 / (d : ℝ)) := by
    calc
      _ ≤ (R : ℝ≥0∞) * W ^ (2 + 4 / (d : ℝ)) := hradial u hu
      _ = (R : ℝ≥0∞) * (W ^ (2 : ℝ)) ^ (1 + 2 / (d : ℝ)) := by
        rw [← ENNReal.rpow_mul, hexp']
      _ ≤ _ := mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hW (by positivity))
  exact (add_le_add hfirst hsecond).trans_eq (by rw [ENNReal.coe_add, add_mul])

/-- The uniform small-ε Sobolev embedding in the diffusion measure itself. -/
theorem section5_linfty_i01_h10_weighted_sobolev
    (d : ℕ) (hd : 3 ≤ d) :
    ∃ S : ℝ≥0, 0 < S ∧ ∀ (ε : ℝ), 0 ≤ ε →
      ∀ u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      let ν := (volume.restrict (Metric.ball (0 : E d) 1)).withDensity
        (fun x => ENNReal.ofReal (ε + ‖x‖ ^ 2))
      eLpNorm u.val.fst (ENNReal.ofReal (2 + 4 / (d : ℝ))) ν ≤
        S * eLpNorm u.val.snd 2 ν := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let q : ℝ := 2 + 4 / (d : ℝ)
  have hq : 0 < q := by dsimp only [q]; positivity
  exact (section5_linfty_i01_h10_weighted_sobolev_integral d hd).elim fun C hC => by
    refine ⟨C ^ (1 / q), NNReal.rpow_pos hC.1, ?_⟩
    intro ε hε u hu ν
    have hdens : Measurable (fun x : E d => ENNReal.ofReal (ε + ‖x‖ ^ 2)) := by fun_prop
    have huf : AEStronglyMeasurable (u.val.fst : E d → ℝ) ν :=
      (Lp.aestronglyMeasurable u.val.fst).mono_ac
      (withDensity_absolutelyContinuous _ _)
    have hug : AEStronglyMeasurable (u.val.snd : E d → E d) ν :=
      (Lp.aestronglyMeasurable u.val.snd).mono_ac
      (withDensity_absolutelyContinuous _ _)
    have hp := ENNReal.rpow_le_rpow (hC.2 ε hε u hu) (by positivity : 0 ≤ 1 / q)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul] at hp
    have hexp : (1 + 2 / (d : ℝ)) * (1 / q) = 1 / 2 := by
      dsimp only [q]
      field_simp
      ring
    rw [hexp] at hp
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top huf,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hug,
      ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofNat]
    dsimp only [ν]
    rw [lintegral_withDensity_eq_lintegral_mul₀ (μ := volume.restrict (Metric.ball (0 : E d) 1)) hdens.aemeasurable
      ((Lp.aestronglyMeasurable u.val.fst).enorm.pow_const q),
      lintegral_withDensity_eq_lintegral_mul₀ (μ := volume.restrict (Metric.ball (0 : E d) 1)) hdens.aemeasurable
        ((Lp.aestronglyMeasurable u.val.snd).enorm.pow_const (2 : ℝ))]
    rw [ENNReal.coe_rpow_of_nonneg _ (by positivity : 0 ≤ 1 / q)]
    exact hp

end PaperFormalization.Internal

end
