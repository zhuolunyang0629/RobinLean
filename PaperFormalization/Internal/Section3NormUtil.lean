module

public import PaperFormalization.Internal.Section3PlanStatementsD
import PaperFormalization.Internal.NormCharacterization
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set

/-! # Section 3 norm utilities

Proofs of `section3_averageL2_shift_statement` and `section3_holder_patch_statement`. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

theorem section3_averageL2_shift : section3_averageL2_shift_statement := by
  intro d S f c c' _hS hpos hfin _hf
  unfold section3AverageL2
  set μ : Measure (EuclideanSpace ℝ (Fin d)) := (volume S)⁻¹ • volume.restrict S with hμdef
  have huniv : μ Set.univ = 1 := by
    rw [hμdef, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos.ne' hfin.ne
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, Measure.coe_zero, Pi.zero_apply] at huniv
    exact zero_ne_one huniv
  have hfun : (fun x => f x - c') = (fun x => f x - c) + (fun _ => c - c') := by
    funext x
    simp only [Pi.add_apply]
    ring
  rw [hfun]
  refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  gcongr
  refine le_of_eq ?_
  rw [eLpNorm_const _ (by norm_num : (2 : ℝ≥0∞) ≠ 0) hμ0, huniv, ENNReal.one_rpow, mul_one,
    Real.enorm_eq_ofReal_abs]

theorem section3_holder_patch : section3_holder_patch_statement := by
  intro d F _ β hβ _hβ1 S f δ M K hδ hM hK hsup hloc
  have hC : 0 ≤ M + 2 * K * δ ^ (-(β : ℝ)) := by positivity
  rw [section3HolderSeminorm_le_iff_all_pairs β S f _ hC]
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  rw [Subtype.edist_eq, edist_dist, edist_dist,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg β), ← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  try dsimp only
  rw [dist_eq_norm]
  have hdβ : 0 ≤ dist x y ^ (β : ℝ) := by positivity
  by_cases hxy : dist x y < δ
  · calc ‖f x - f y‖ ≤ M * dist x y ^ (β : ℝ) := hloc x hx y hy hxy
      _ ≤ (M + 2 * K * δ ^ (-(β : ℝ))) * dist x y ^ (β : ℝ) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hdβ
  · have hxy' : δ ≤ dist x y := le_of_not_gt hxy
    have h1 : ‖f x - f y‖ ≤ 2 * K :=
      (norm_sub_le _ _).trans (by linarith [hsup x hx, hsup y hy])
    have hδβ : 0 < δ ^ (β : ℝ) := Real.rpow_pos_of_pos hδ _
    have h2 : 1 ≤ δ ^ (-(β : ℝ)) * dist x y ^ (β : ℝ) := by
      rw [Real.rpow_neg hδ.le, inv_mul_eq_div, one_le_div hδβ]
      exact Real.rpow_le_rpow hδ.le hxy' (by positivity)
    calc ‖f x - f y‖ ≤ 2 * K := h1
      _ ≤ 2 * K * (δ ^ (-(β : ℝ)) * dist x y ^ (β : ℝ)) :=
        le_mul_of_one_le_right (by positivity) h2
      _ = 2 * K * δ ^ (-(β : ℝ)) * dist x y ^ (β : ℝ) := by ring
      _ ≤ (M + 2 * K * δ ^ (-(β : ℝ))) * dist x y ^ (β : ℝ) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM) hdβ

end PaperFormalization.Internal
