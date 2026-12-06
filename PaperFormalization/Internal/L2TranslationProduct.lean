module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.NormNum

/-!
# Product integrability of weighted L² translation differences

An integrable scalar kernel and an L² function give a genuinely integrable
weighted translation difference on the product with every finite-measure set.
The finite-set L¹ bound follows from the L¹–L² exponent comparison.
-/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal

namespace PaperFormalization.Internal

/-- Weighted translation differences of an L² function are integrable in
both variables when the space variable is restricted to a finite-measure set. -/
theorem integrable_smul_l2_translate_sub_prod_restrict
    {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : EuclideanSpace ℝ (Fin d) → F}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 volume) (hρ : Integrable ρ volume)
    (s : Set (EuclideanSpace ℝ (Fin d))) (hs : volume s < ⊤) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        ρ p.1 • (f (p.2 - p.1) - f p.2))
      (volume.prod (volume.restrict s)) := by
  let : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hs.ne
  let D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → F :=
    fun y x => f (x - y) - f x
  let N : ℝ≥0∞ := eLpNorm f 2 volume
  let B : ℝ≥0∞ := (N + N) * (volume s) ^ (1 / (2 : ℝ))
  have hN : N < ⊤ := hf.eLpNorm_lt_top
  have hB : B < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hN, hN⟩)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hs.ne)
  have hD (y : EuclideanSpace ℝ (Fin d)) : MemLp (D y) 2 volume := by
    exact (hf.comp_measurePreserving (measurePreserving_sub_right volume y)).sub hf
  have hD_norm (y : EuclideanSpace ℝ (Fin d)) :
      eLpNorm (D y) 2 volume ≤ N + N := by
    calc
      eLpNorm (D y) 2 volume ≤
          eLpNorm (fun x => f (x - y)) 2 volume + eLpNorm f 2 volume :=
        eLpNorm_sub_le (by norm_num)
      _ = N + N :=
        congrArg (fun z : ℝ≥0∞ => z + N)
          (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
            (measurePreserving_sub_right volume y))
  have h_exp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal =
      1 / (2 : ℝ) := by norm_num
  have hD_one (y : EuclideanSpace ℝ (Fin d)) :
      eLpNorm (D y) 1 (volume.restrict s) ≤ B := by
    have hcompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (p := 1) (q := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      ((hD y).restrict s).aestronglyMeasurable
    have hcompare' : eLpNorm (D y) 1 (volume.restrict s) ≤
        eLpNorm (D y) 2 (volume.restrict s) * (volume s) ^ (1 / (2 : ℝ)) := by
      simpa only [h_exp, Measure.restrict_apply_univ] using hcompare
    calc
      eLpNorm (D y) 1 (volume.restrict s) ≤
          eLpNorm (D y) 2 (volume.restrict s) * (volume s) ^ (1 / (2 : ℝ)) :=
        hcompare'
      _ ≤ eLpNorm (D y) 2 volume * (volume s) ^ (1 / (2 : ℝ)) :=
        mul_le_mul_left (eLpNorm_mono_measure (D y) Measure.restrict_le_self) _
      _ ≤ B := mul_le_mul_left (hD_norm y) _
  have hD_int (y : EuclideanSpace ℝ (Fin d)) :
      Integrable (D y) (volume.restrict s) :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) ((hD y).restrict s)
  have hD_integral (y : EuclideanSpace ℝ (Fin d)) :
      (∫ x in s, ‖D y x‖ ∂volume) ≤ B.toReal := by
    calc
      (∫ x in s, ‖D y x‖ ∂volume) =
          (eLpNorm (D y) 1 (volume.restrict s)).toReal := by
        rw [integral_norm_eq_lintegral_enorm (hD_int y).aestronglyMeasurable,
          eLpNorm_one_eq_lintegral_enorm (hD_int y).aestronglyMeasurable]
      _ ≤ B.toReal := ENNReal.toReal_mono hB.ne (hD_one y)
  let K : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → F :=
    fun p => ρ p.1 • (f (p.2 - p.1) - f p.2)
  have hshift : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        f (p.1 - p.2)) (volume.prod volume) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant volume volume)
  have hK_full : AEStronglyMeasurable K (volume.prod volume) := by
    exact hρ.aestronglyMeasurable.comp_fst.smul
      (hshift.prod_swap.sub hf.aestronglyMeasurable.comp_snd)
  have hK : AEStronglyMeasurable K (volume.prod (volume.restrict s)) :=
    hK_full.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hK_slice (y : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun x => K (y, x)) (volume.restrict s) := by
    change Integrable (fun x => ρ y • D y x) (volume.restrict s)
    exact Integrable.smul (ρ y) (hD_int y)
  have hmajorant : Integrable (fun y => |ρ y| * B.toReal) volume := by
    simpa only [Real.norm_eq_abs] using hρ.norm.mul_const B.toReal
  have hinner_meas : AEStronglyMeasurable
      (fun y => ∫ x in s, ‖K (y, x)‖ ∂volume) volume :=
    hK.norm.integral_prod_right'
  have hinner_bound (y : EuclideanSpace ℝ (Fin d)) :
      ‖∫ x in s, ‖K (y, x)‖ ∂volume‖ ≤ |ρ y| * B.toReal := by
    calc
      ‖∫ x in s, ‖K (y, x)‖ ∂volume‖ =
          ∫ x in s, ‖K (y, x)‖ ∂volume :=
        Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg (K (y, x)))
      _ = |ρ y| * ∫ x in s, ‖D y x‖ ∂volume := by
        simp only [K, D, norm_smul, Real.norm_eq_abs, integral_const_mul]
      _ ≤ |ρ y| * B.toReal :=
        mul_le_mul_of_nonneg_left (hD_integral y) (abs_nonneg (ρ y))
  have hinner_int : Integrable
      (fun y => ∫ x in s, ‖K (y, x)‖ ∂volume) volume :=
    hmajorant.mono' hinner_meas (Filter.Eventually.of_forall hinner_bound)
  exact (integrable_prod_iff hK).mpr
    ⟨Filter.Eventually.of_forall hK_slice, hinner_int⟩

end PaperFormalization.Internal

end
