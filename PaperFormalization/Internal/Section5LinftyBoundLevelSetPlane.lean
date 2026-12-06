module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Plane superlevel Holder and measure-power estimates -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace PaperFormalization.Internal

/-- The L2-L6 Holder estimate on a finite-measure superlevel set. -/
theorem section5_linfty_plane_level_set_holder
    {α : Type*} [MeasurableSpace α] (m : Measure α) (A : Set α)
    (hA : MeasurableSet A) (hAfin : m A < ⊤)
    (f g : α → ℝ) (hf : MemLp f 2 m) (hg : MemLp g 6 m)
    (hgsupp : ∀ᵐ x ∂m, x ∉ A → g x = 0) :
    |∫ x, f x * g x ∂m| ≤
      (eLpNorm f 2 m).toReal * (eLpNorm g 6 m).toReal * (m.real A) ^ (1 / 3 : ℝ) := by
  have : ENNReal.HolderTriple 2 6 (3 / 2) := ENNReal.HolderTriple.of_toReal
    ⟨by norm_num [ENNReal.toReal_div], by norm_num, by norm_num⟩
  have : ENNReal.HolderTriple (3 / 2) 3 1 := ENNReal.HolderTriple.of_toReal
    ⟨by norm_num [ENNReal.toReal_div], by norm_num [ENNReal.toReal_div], by norm_num⟩
  let I := A.indicator (fun _ : α => (1 : ℝ))
  have hI : MemLp I 3 m := memLp_indicator_const 3 hA.nullMeasurableSet 1 (Or.inr hAfin.ne)
  have hprod : MemLp (fun x => f x * g x) (3 / 2 : ℝ≥0∞) m := hf.mul hg
  have hPI : MemLp (fun x => f x * g x * I x) 1 m := hprod.mul hI
  have heq : (fun x => f x * g x * I x) =ᵐ[m] (fun x => f x * g x) := by
    filter_upwards [hgsupp] with x hx
    by_cases h : x ∈ A
    · simp only [I, Set.indicator_of_mem h, mul_one]
    · simp only [I, Set.indicator_of_notMem h, hx h, mul_zero]
  have hInt : Integrable (fun x => f x * g x) m :=
    memLp_one_iff_integrable.mp ((memLp_congr_ae heq).mp hPI)
  have hOne : eLpNorm (fun x => f x * g x) 1 m ≤
      eLpNorm f 2 m * eLpNorm g 6 m * eLpNorm I 3 m := by
    calc
      eLpNorm (fun x => f x * g x) 1 m = eLpNorm (fun x => f x * g x * I x) 1 m :=
        eLpNorm_congr_ae heq.symm
      _ ≤ eLpNorm (fun x => f x * g x) (3 / 2) m * eLpNorm I 3 m :=
        eLpNorm_smul_le_mul_eLpNorm hprod.aestronglyMeasurable hI.aestronglyMeasurable
      _ ≤ _ := mul_le_mul_left
        (eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable) _
  have hInorm : eLpNorm I 3 m = (m A) ^ (1 / 3 : ℝ) := by
    rw [eLpNorm_indicator_const hA.nullMeasurableSet (by norm_num : (3 : ℝ≥0∞) ≠ 0)
      (by norm_num : (3 : ℝ≥0∞) ≠ ⊤)]
    simp only [Real.enorm_eq_ofReal_abs, abs_one, ENNReal.ofReal_one, one_mul, ENNReal.toReal_ofNat]
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hI.eLpNorm_ne_top) hOne
  rw [hInorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hreal
  calc
    |∫ x, f x * g x ∂m| ≤ ∫ x, ‖f x * g x‖ ∂m := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := m) (fun x => f x * g x)
    _ = (eLpNorm (fun x => f x * g x) 1 m).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm hInt.aestronglyMeasurable,
        integral_norm_eq_lintegral_enorm hInt.aestronglyMeasurable]
    _ ≤ _ := hreal

/-- Finite-volume interpolation of the two measure powers used in dimension two. -/
theorem section5_linfty_measure_half_le_third
    (a V : ℝ) (ha : 0 ≤ a) (hAV : a ≤ V) :
    a ^ (1 / 2 : ℝ) ≤ V ^ (1 / 6 : ℝ) * a ^ (1 / 3 : ℝ) := by
  by_cases hz : a = 0
  · simp only [hz, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), mul_zero, le_refl]
  · have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    calc
      a ^ (1 / 2 : ℝ) = a ^ (1 / 6 : ℝ) * a ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hp]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ha hAV (by norm_num : (0 : ℝ) ≤ 1 / 6)) (Real.rpow_nonneg ha _)

/-- Raising a superlevel norm estimate to its positive exponent. -/
theorem section5_linfty_superlevel_rpow_bound_of_power
    (a b c t q θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 < t) (hq : 0 < q)
    (h : t * a ^ (1 / q) ≤ c * b ^ θ) :
    a ≤ (c / t) ^ q * b ^ (θ * q) := by
  have hp := Real.rpow_le_rpow (mul_nonneg ht.le (Real.rpow_nonneg ha _)) h hq.le
  rw [Real.mul_rpow ht.le (Real.rpow_nonneg ha _),
    Real.mul_rpow hc (Real.rpow_nonneg hb _), ← Real.rpow_mul ha, ← Real.rpow_mul hb] at hp
  have hi : 1 / q * q = 1 := by field_simp
  rw [hi, Real.rpow_one] at hp
  rw [Real.div_rpow hc ht.le]
  calc
    a ≤ (c ^ q * b ^ (θ * q)) / t ^ q :=
      (le_div_iff₀ (Real.rpow_pos_of_pos ht q)).mpr (by simpa only [mul_comm] using hp)
    _ = c ^ q / t ^ q * b ^ (θ * q) := by ring

end PaperFormalization.Internal

end
