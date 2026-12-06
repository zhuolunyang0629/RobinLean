module

public import PaperFormalization.Internal.Section5LinftyBoundSobolev
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import PaperFormalization.Internal.Section5LinftyBoundLevelSetHolder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Lemma 5.3 for `0 < ε ≤ 1`: Hölder estimates -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
namespace PaperFormalization.Internal

/-- Hölder interpolation between the critical norm of w*v and the L² norm of v. -/
theorem section5_linfty_i01_weighted_holder
    {α : Type*} [MeasurableSpace α] (m : Measure α)
    (d : ℕ) (hd : 3 ≤ d) (w v : α → ℝ)
    (hw : AEStronglyMeasurable w m) (hv : AEStronglyMeasurable v m) :
    (∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) * ‖v x‖ₑ ^ (2 + 4 / (d : ℝ)) ∂m) ≤
      eLpNorm (fun x => w x * v x) ((2 * d / (d - 2) : ℝ≥0) : ℝ≥0∞) m ^ (2 : ℝ) *
        eLpNorm v 2 m ^ (4 / (d : ℝ)) := by
  have hdR : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt (by linarith only [hdR])
  have hden : 0 < (d : ℝ) - 2 := sub_pos.mpr hdR
  have hden0 : (d : ℝ) - 2 ≠ 0 := hden.ne'
  let a : ℝ := (d : ℝ) / ((d : ℝ) - 2)
  let b : ℝ := (d : ℝ) / 2
  let Q : ℝ≥0 := 2 * d / (d - 2)
  have hQ : (Q : ℝ) = 2 * (d : ℝ) / ((d : ℝ) - 2) := by
    dsimp only [Q]
    rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub (by exact_mod_cast hdR.le)]
    simp only [NNReal.coe_ofNat, NNReal.coe_natCast]
  have hQ0 : Q ≠ 0 := by
    apply ne_of_gt
    apply NNReal.coe_pos.mp
    rw [hQ]
    positivity
  have hab : Real.HolderConjugate a b := by
    apply Real.holderConjugate_iff.mpr
    constructor
    · dsimp [a]
      exact (one_lt_div hden).2 (by linarith)
    · dsimp [a, b]
      field_simp
      ring
  have h₂a : 2 * a = (Q : ℝ) := by
    rw [hQ]
    dsimp [a]
    ring
  have hQdiv : (Q : ℝ) * (1 / a) = 2 := by
    rw [hQ]
    dsimp [a]
    field_simp
  have h₄b : (4 / (d : ℝ)) * b = 2 := by
    dsimp [b]
    field_simp
    ring
  have h₂b : 2 * (1 / b) = 4 / (d : ℝ) := by
    dsimp [b]
    field_simp
    ring
  have hmeas : AEStronglyMeasurable (fun x : α => w x * v x) m :=
    hw.mul hv
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq m hab
    (hmeas.enorm.pow_const (2 : ℝ)) (hv.enorm.pow_const (4 / (d : ℝ)))
  have hleft : (∫⁻ x, (‖w x * v x‖ₑ ^ (2 : ℝ)) * ‖v x‖ₑ ^ (4 / (d : ℝ)) ∂m) =
      ∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) * ‖v x‖ₑ ^ (2 + 4 / (d : ℝ)) ∂m := by
    apply lintegral_congr
    intro x
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by positivity)]
  have hfirst : (∫⁻ x, (‖w x * v x‖ₑ ^ (2 : ℝ)) ^ a ∂m) ^ (1 / a) =
      eLpNorm (fun x => w x * v x) Q m ^ (2 : ℝ) := by
    simp_rw [← ENNReal.rpow_mul, h₂a]
    rw [← eLpNorm_nnreal_pow_eq_lintegral hQ0 hmeas, ← ENNReal.rpow_mul, hQdiv]
  have hsecond : (∫⁻ x, (‖v x‖ₑ ^ (4 / (d : ℝ))) ^ b ∂m) ^ (1 / b) =
      eLpNorm v 2 m ^ (4 / (d : ℝ)) := by
    simp_rw [← ENNReal.rpow_mul, h₄b]
    have hv2 : eLpNorm v 2 m ^ (2 : ℝ) = ∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ) ∂m := by
      simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat] using
        (eLpNorm_nnreal_pow_eq_lintegral (μ := m)
          (by norm_num : (2 : ℝ≥0) ≠ 0) hv)
    rw [← hv2, ← ENNReal.rpow_mul, h₂b]
  change (∫⁻ x, (‖w x * v x‖ₑ ^ (2 : ℝ)) * ‖v x‖ₑ ^ (4 / (d : ℝ)) ∂m) ≤ _ at hholder
  rw [hleft, hfirst, hsecond] at hholder
  exact hholder

/-- Holder on a supported level set with the general measure exponent. -/
theorem section5_linfty_i01_level_set_holder
    {α : Type*} [MeasurableSpace α] (m : Measure α) (A : Set α)
    (_hA : MeasurableSet A) (hAfin : m A < ⊤)
    (p q r : ℝ≥0∞) [ENNReal.HolderTriple p q r]
    (hr : 1 ≤ r) (hθ : 0 ≤ 1 - 1 / r.toReal)
    (f g : α → ℝ) (hf : MemLp f p m) (hg : MemLp g q m)
    (hgsupp : ∀ᵐ x ∂m, x ∉ A → g x = 0) :
    |∫ x, f x * g x ∂m| ≤ (eLpNorm f p m).toReal * (eLpNorm g q m).toReal *
      (m.real A) ^ (1 - 1 / r.toReal) := by
  have heq : (∫ x, f x * g x ∂m) = ∫ x in A, f x * g x ∂m := by
    apply (setIntegral_eq_integral_of_ae_compl_eq_zero _).symm
    filter_upwards [hgsupp] with x hx hmem
    rw [hx hmem, mul_zero]
  have hfg : MemLp (fun x => f x * g x) r m := hf.mul hg
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := m.restrict A) hr
    hfg.aestronglyMeasurable.restrict
  simp only [ENNReal.toReal_one, div_one, Measure.restrict_apply_univ] at hcmp
  have hprod : eLpNorm (fun x => f x * g x) r (m.restrict A) ≤
      eLpNorm f p m * eLpNorm g q m :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable)
  have hbound : eLpNorm (fun x => f x * g x) 1 (m.restrict A) ≤
      eLpNorm f p m * eLpNorm g q m * (m A) ^ (1 - 1 / r.toReal) :=
    hcmp.trans (mul_le_mul' hprod le_rfl)
  have hfin : eLpNorm f p m * eLpNorm g q m * (m A) ^ (1 - 1 / r.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hθ hAfin.ne)
  have hreal := ENNReal.toReal_mono hfin hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hreal
  rw [heq]
  calc
    |∫ x in A, f x * g x ∂m| ≤ ∫ x in A, ‖f x * g x‖ ∂m := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := m.restrict A) (fun x => f x * g x)
    _ = (eLpNorm (fun x => f x * g x) 1 (m.restrict A)).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm hfg.aestronglyMeasurable.restrict,
        integral_norm_eq_lintegral_enorm hfg.aestronglyMeasurable.restrict]
    _ ≤ _ := hreal

end PaperFormalization.Internal

end
