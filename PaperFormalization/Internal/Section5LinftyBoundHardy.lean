module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # A compact-smooth Hardy estimate without a singular weight -/

set_option autoImplicit false

public section
open MeasureTheory
open scoped ContDiff
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))

/-- Derivative of the square in a fixed Euclidean direction. -/
theorem section5_linfty_square_fderiv (d : ℕ) (v : E d → ℝ)
    (hv : ContDiff ℝ 1 v) (x z : E d) :
    fderiv ℝ (fun x => v x ^ 2) x z = 2 * v x * fderiv ℝ v x z := by
  rw [fderiv_fun_pow 2 (hv.differentiable_one x)]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
  norm_num

/-- The weighted gradient energy is integrable for a compact C¹ function. -/
theorem section5_linfty_smooth_hardy_integrable (d : ℕ) (v : E d → ℝ)
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    Integrable (fun x => ‖x‖ ^ 2 * ‖gradient v x‖ ^ 2) := by
  have hgc : Continuous (gradient v) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
      (hv.continuous_fderiv one_ne_zero)
  have hgcompact : HasCompactSupport (gradient v) :=
    (hc.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ (E d)).symm)
  have hw : Continuous (fun x : E d => ‖x‖ ^ 2) := continuous_norm.pow 2
  have hn : Continuous (fun x : E d => ‖gradient v x‖ ^ 2) := hgc.norm.pow 2
  have hs : HasCompactSupport (fun x : E d => ‖gradient v x‖ ^ 2) :=
    hgcompact.comp_left (g := fun z : E d => ‖z‖ ^ 2) (by simp)
  have hm : HasCompactSupport (fun x : E d => ‖x‖ ^ 2 * ‖gradient v x‖ ^ 2) :=
    hs.mul_left (f := fun x : E d => ‖x‖ ^ 2)
  exact (hw.mul hn).integrable_of_hasCompactSupport hm

/-- The scalar Young estimate used in the nonsingular Hardy argument. -/
theorem section5_linfty_hardy_young (a b c R S : ℝ) (_hR : 0 ≤ R) (hS : 0 ≤ S)
    (hb : |b| ≤ S) (hc : |c| ≤ R) :
    -(2 * a * b * c) ≤ a ^ 2 / 2 + 2 * (R ^ 2 * S ^ 2) := by
  calc
    -(2 * a * b * c) ≤ |2 * a * b * c| := neg_le_abs _
    _ = 2 * |a| * |b| * |c| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * |a| * S * R :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hc
        (abs_nonneg _) (by positivity)
    _ ≤ a ^ 2 / 2 + 2 * (R ^ 2 * S ^ 2) := by
      nlinarith only [sq_nonneg (|a| - 2 * R * S), sq_abs a]

/-- A compact C¹ square may be integrated by parts against a unit coordinate. -/
theorem section5_linfty_smooth_hardy_parts
    (d : ℕ) (e : E d) (he : ‖e‖ = 1) (v : E d → ℝ)
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    Integrable (fun x => 2 * v x * fderiv ℝ v x e * inner ℝ e x) ∧
      (∫ x, v x ^ 2) = -(∫ x, 2 * v x * fderiv ℝ v x e * inner ℝ e x) := by
  let l : E d → ℝ := fun x => inner ℝ e x
  have hl : ContDiff ℝ 1 l := (innerSL ℝ e).contDiff
  have hld (x : E d) : fderiv ℝ l x e = 1 := by
    change fderiv ℝ (innerSL ℝ e) x e = 1
    rw [(innerSL ℝ e).fderiv, innerSL_apply_apply, real_inner_self_eq_norm_sq, he, one_pow]
  have hf : ContDiff ℝ 1 (fun x => v x ^ 2) := hv.pow 2
  have hfc : HasCompactSupport (fun x => v x ^ 2) :=
    hc.comp_left (g := fun a : ℝ => a ^ (2 : ℕ)) (by simp)
  have hfd : Continuous (fun x => fderiv ℝ (fun x => v x ^ 2) x e) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hfdc : HasCompactSupport (fun x => fderiv ℝ (fun x => v x ^ 2) x e) :=
    (hfc.fderiv ℝ).comp_left (g := fun L : E d →L[ℝ] ℝ => L e) rfl
  have hdint : Integrable (fun x => fderiv ℝ (fun x => v x ^ 2) x e * l x) :=
    (hfd.mul hl.continuous).integrable_of_hasCompactSupport hfdc.mul_right
  have hvint : Integrable (fun x => v x ^ 2) :=
    hf.continuous.integrable_of_hasCompactSupport hfc
  have hprodint : Integrable (fun x => v x ^ 2 * l x) :=
    (hf.continuous.mul hl.continuous).integrable_of_hasCompactSupport hfc.mul_right
  have hid := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hdint
    (show Integrable (fun x => v x ^ 2 * fderiv ℝ l x e) by
      simpa only [hld, mul_one] using hvint) hprodint
    (fun x _ => hf.differentiable_one x) (fun x _ => hl.differentiable_one x)
  constructor
  · simpa only [section5_linfty_square_fderiv d v hv, l] using hdint
  · simpa only [hld, mul_one, section5_linfty_square_fderiv d v hv, l] using hid

/-- A nonsingular Hardy estimate, obtained by integration by parts in a unit direction. -/
theorem section5_linfty_smooth_hardy_direction
    (d : ℕ) (e : E d) (he : ‖e‖ = 1) (v : E d → ℝ)
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    (∫ x, v x ^ 2) ≤ 4 * ∫ x, ‖x‖ ^ 2 * ‖gradient v x‖ ^ 2 := by
  have hp := section5_linfty_smooth_hardy_parts d e he v hv hc
  have hvint : Integrable (fun x => v x ^ 2) :=
    (hv.pow 2).continuous.integrable_of_hasCompactSupport
      (hc.comp_left (g := fun a : ℝ => a ^ (2 : ℕ)) (by simp))
  have henergy := section5_linfty_smooth_hardy_integrable d v hv hc
  have hyoung (x : E d) : -(2 * v x * fderiv ℝ v x e * inner ℝ e x) ≤
      v x ^ 2 / 2 + 2 * (‖x‖ ^ 2 * ‖gradient v x‖ ^ 2) := by
    apply section5_linfty_hardy_young _ _ _ _ _ (norm_nonneg _) (norm_nonneg _)
    · rw [← inner_gradient_left]
      simpa only [Real.norm_eq_abs, he, mul_one] using norm_inner_le_norm (𝕜 := ℝ) (gradient v x) e
    · simpa only [Real.norm_eq_abs, he, one_mul] using norm_inner_le_norm (𝕜 := ℝ) e x
  have hle := integral_mono hp.1.neg ((hvint.div_const 2).add (henergy.const_mul 2)) hyoung
  simp only [Pi.neg_apply, Pi.add_apply] at hle
  rw [integral_neg, ← hp.2, integral_add (hvint.div_const 2) (henergy.const_mul 2),
    integral_div, integral_const_mul] at hle
  linarith only [hle]

/-- The compact-smooth Hardy estimate holds in every positive Euclidean dimension. -/
theorem section5_linfty_smooth_hardy
    (d : ℕ) (hd : 1 ≤ d) (v : E d → ℝ)
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    (∫ x, v x ^ 2) ≤ 4 * ∫ x, ‖x‖ ^ 2 * ‖gradient v x‖ ^ 2 := by
  let i : Fin d := ⟨0, by omega⟩
  exact section5_linfty_smooth_hardy_direction d (PiLp.single 2 i (1 : ℝ))
    (by simp only [PiLp.norm_single, norm_one]) v hv hc

end PaperFormalization.Internal

end
