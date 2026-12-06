module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Holder and norm estimates on finite superlevel sets -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace PaperFormalization.Internal

/-- The L² size of a finite-measure set's indicator is its square-root measure. -/
theorem section5_linfty_indicator_l2_norm
    {α : Type*} [MeasurableSpace α] (m : Measure α) (A : Set α)
    (hA : MeasurableSet A) (hAfin : m A < ⊤) :
    ∃ hI : MemLp (A.indicator (fun _ : α => (1 : ℝ))) 2 m,
      ‖hI.toLp (A.indicator (fun _ : α => (1 : ℝ)))‖ = (m.real A) ^ (1 / 2 : ℝ) := by
  have hI : MemLp (A.indicator (fun _ : α => (1 : ℝ))) 2 m :=
    memLp_indicator_const 2 hA.nullMeasurableSet 1 (Or.inr hAfin.ne)
  refine ⟨hI, ?_⟩
  rw [Lp.norm_toLp, eLpNorm_indicator_const hA.nullMeasurableSet (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  simp only [Real.enorm_eq_ofReal_abs, abs_one, ENNReal.ofReal_one, one_mul,
    ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, Measure.real]

/-- Hölder on a superlevel set, with the square-root measure factor exposed. -/
theorem section5_linfty_level_set_holder
    {α : Type*} [MeasurableSpace α] (m : Measure α) (A : Set α)
    (hA : MeasurableSet A) (hAfin : m A < ⊤)
    (p q : ℝ≥0∞) [ENNReal.HolderTriple p q 2]
    (f g : α → ℝ) (hf : MemLp f p m) (hg : MemLp g q m)
    (hgsupp : ∀ᵐ x ∂m, x ∉ A → g x = 0) :
    |∫ x, f x * g x ∂m| ≤
      (eLpNorm f p m).toReal * (eLpNorm g q m).toReal * (m.real A) ^ (1 / 2 : ℝ) := by
  have hfg : MemLp (fun x => f x * g x) 2 m := hf.mul hg
  exact (section5_linfty_indicator_l2_norm m A hA hAfin).elim fun hI hInorm => by
    let F := hfg.toLp (fun x => f x * g x)
    let I := hI.toLp (A.indicator (fun _ : α => (1 : ℝ)))
    have hid : inner ℝ F I = ∫ x, f x * g x ∂m := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hfg.coeFn_toLp, hI.coeFn_toLp, hgsupp] with x hx hy hs
      rw [hx, hy, Real.inner_apply]
      by_cases h : x ∈ A
      · simp only [Set.indicator_of_mem h, mul_one]
      · simp only [Set.indicator_of_notMem h, hs h, mul_zero]
    have hFnorm : ‖F‖ ≤ (eLpNorm f p m).toReal * (eLpNorm g q m).toReal := by
      rw [Lp.norm_toLp, ← ENNReal.toReal_mul]
      apply ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
      exact eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable
    calc
      |∫ x, f x * g x ∂m| = |inner ℝ F I| := congrArg abs hid.symm
      _ ≤ ‖F‖ * ‖I‖ := abs_real_inner_le_norm F I
      _ ≤ ((eLpNorm f p m).toReal * (eLpNorm g q m).toReal) * ‖I‖ :=
        mul_le_mul_of_nonneg_right hFnorm (norm_nonneg _)
      _ = _ := by rw [hInorm]

/-- The higher superlevel set is controlled by the lower truncation's Lq norm. -/
theorem section5_linfty_superlevel_truncation_lower
    {α : Type*} [MeasurableSpace α] (m : Measure α)
    (u v : α → ℝ) (hu : Measurable u) (q : ℝ≥0) (hq : 0 < q)
    (hv : MemLp v (q : ℝ≥0∞) m) (k h : ℝ) (hkh : k < h)
    (hrep : v =ᵐ[m] fun x => max (u x - k) 0) :
    (h - k) * (m.real {x | h < u x}) ^ (1 / (q : ℝ)) ≤
      (eLpNorm v q m).toReal := by
  let A := {x | h < u x}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hu
  have hmono : eLpNorm (A.indicator (fun _ : α => h - k)) q m ≤ eLpNorm v q m := by
    apply eLpNorm_mono_ae (aestronglyMeasurable_const.indicator hA)
    filter_upwards [hrep] with x hx
    by_cases hmem : x ∈ A
    · rw [Set.indicator_of_mem hmem, hx, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hkh.le), abs_of_nonneg (le_max_right _ _)]
      exact (sub_le_sub_right hmem.le k).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact norm_nonneg _
  have hmono' := ENNReal.toReal_mono hv.eLpNorm_ne_top hmono
  rw [eLpNorm_indicator_const hA.nullMeasurableSet (by exact_mod_cast hq.ne') ENNReal.coe_ne_top,
    Real.enorm_of_nonneg (sub_nonneg.mpr hkh.le), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hkh.le), ← ENNReal.toReal_rpow,
    ENNReal.coe_toReal] at hmono'
  exact hmono'

/-- Algebra after raising the truncation bound to its positive exponent. -/
theorem section5_linfty_superlevel_rpow_bound
    (a b c t q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 < t) (hq : 0 < q)
    (h : t * a ^ (1 / q) ≤ c * b ^ (1 / 2 : ℝ)) :
    a ≤ (c / t) ^ q * b ^ (q / 2) := by
  have hp := Real.rpow_le_rpow
    (mul_nonneg ht.le (Real.rpow_nonneg ha _)) h hq.le
  rw [Real.mul_rpow ht.le (Real.rpow_nonneg ha _),
    Real.mul_rpow hc (Real.rpow_nonneg hb _), ← Real.rpow_mul ha,
    ← Real.rpow_mul hb] at hp
  have hi : 1 / q * q = 1 := by field_simp
  have hj : (1 / 2 : ℝ) * q = q / 2 := by ring
  rw [hi, hj, Real.rpow_one] at hp
  rw [Real.div_rpow hc ht.le]
  calc
    a ≤ (c ^ q * b ^ (q / 2)) / t ^ q :=
      (le_div_iff₀ (Real.rpow_pos_of_pos ht q)).mpr
        (by simpa only [mul_comm] using hp)
    _ = c ^ q / t ^ q * b ^ (q / 2) := by ring

end PaperFormalization.Internal

end
