module

public import PaperFormalization.Internal.Section5LinftyBoundHardy
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Smooth radial regularization and its quantitative Lp limit -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal ContDiff Topology
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))

/-- The regularized radius lies between the radius and its absolute regularization error. -/
theorem section5_linfty_regularized_radius_bounds (r δ : ℝ) (hr : 0 ≤ r) :
    r ≤ Real.sqrt (r ^ 2 + δ ^ 2) ∧ Real.sqrt (r ^ 2 + δ ^ 2) ≤ r + |δ| := by
  constructor
  · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg δ))
  · apply Real.sqrt_le_iff.mpr
    constructor
    · exact add_nonneg hr (abs_nonneg δ)
    · nlinarith only [mul_nonneg hr (abs_nonneg δ), sq_abs δ]

/-- A nonzero regularization makes the radial weight smooth at the origin. -/
theorem section5_linfty_regularized_radius_contDiff
    (d : ℕ) (δ : ℝ) (hδ : δ ≠ 0) :
    ContDiff ℝ ∞ (fun x : E d => Real.sqrt (‖x‖ ^ 2 + δ ^ 2)) := by
  apply ((contDiff_norm_sq ℝ).add contDiff_const).sqrt
  intro x
  exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) (sq_pos_of_ne_zero hδ))

/-- The derivative of the regularized radius has operator norm at most one. -/
theorem section5_linfty_regularized_radius_derivative
    (d : ℕ) (δ : ℝ) (hδ : δ ≠ 0) (x : E d) :
    ‖fderiv ℝ (fun y : E d => Real.sqrt (‖y‖ ^ 2 + δ ^ 2)) x‖ ≤ 1 := by
  have hp : 0 < ‖x‖ ^ 2 + δ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) (sq_pos_of_ne_zero hδ)
  have hs : 0 < Real.sqrt (‖x‖ ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr hp
  rw [fderiv_sqrt (((contDiff_norm_sq ℝ).differentiable_one x).add_const _) hp.ne',
    fderiv_add_const, fderiv_norm_sq_apply]
  rw [show (2 : ℕ) • innerSL ℝ x = (2 : ℝ) • innerSL ℝ x by simp only [two_smul], smul_smul]
  have hc : (1 / (2 * Real.sqrt (‖x‖ ^ 2 + δ ^ 2))) * 2 =
      (Real.sqrt (‖x‖ ^ 2 + δ ^ 2))⁻¹ := by field_simp
  rw [hc, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), innerSL_apply_norm]
  rw [inv_mul_eq_div, div_le_one hs]
  exact (section5_linfty_regularized_radius_bounds ‖x‖ δ (norm_nonneg x)).1

/-- The regularization error in every Lp seminorm is bounded by the scalar error. -/
theorem section5_linfty_regularization_eLpNorm_error
    (d : ℕ) (v : E d → ℝ) (hv : AEStronglyMeasurable v volume)
    (p : ℝ≥0∞) (δ : ℝ) :
    eLpNorm (fun x => Real.sqrt (‖x‖ ^ 2 + δ ^ 2) * v x - ‖x‖ * v x) p volume ≤
      ENNReal.ofReal |δ| * eLpNorm v p volume := by
  have hrcont : Continuous (fun x : E d => Real.sqrt (‖x‖ ^ 2 + δ ^ 2)) :=
    (continuous_norm.pow 2 |>.add continuous_const).sqrt
  calc
    eLpNorm (fun x => Real.sqrt (‖x‖ ^ 2 + δ ^ 2) * v x - ‖x‖ * v x) p volume ≤
        eLpNorm (fun x => |δ| * v x) p volume := by
      apply eLpNorm_mono ((hrcont.aestronglyMeasurable.mul hv).sub
        (continuous_norm.aestronglyMeasurable.mul hv))
      intro x
      have hb := section5_linfty_regularized_radius_bounds ‖x‖ δ (norm_nonneg x)
      change ‖Real.sqrt (‖x‖ ^ 2 + δ ^ 2) * v x - ‖x‖ * v x‖ ≤ ‖|δ| * v x‖
      rw [← sub_mul (Real.sqrt (‖x‖ ^ 2 + δ ^ 2)) ‖x‖ (v x), norm_mul, norm_mul, Real.norm_eq_abs (|δ|), abs_abs,
        Real.norm_eq_abs (Real.sqrt _ - ‖x‖), abs_of_nonneg (sub_nonneg.mpr hb.1)]
      exact mul_le_mul_of_nonneg_right (by linarith only [hb.2]) (norm_nonneg _)
    _ = _ := by
      change eLpNorm (|δ| • v) p volume = _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_abs]

/-- The regularized weighted test converges in Lp for every Lp input. -/
theorem section5_linfty_regularization_tendsto_eLpNorm_zero
    (d : ℕ) (v : E d → ℝ) (p : ℝ≥0∞) (hv : MemLp v p volume) :
    Tendsto (fun δ : ℝ =>
      eLpNorm (fun x => Real.sqrt (‖x‖ ^ 2 + δ ^ 2) * v x - ‖x‖ * v x) p volume)
      (𝓝 0) (𝓝 0) := by
  have ht : Tendsto (fun δ : ℝ => ENNReal.ofReal |δ| * eLpNorm v p volume)
      (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero, ENNReal.ofReal_zero, zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (continuous_abs.tendsto (0 : ℝ)))
        (Or.inr hv.eLpNorm_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le)
    (section5_linfty_regularization_eLpNorm_error d v hv.aestronglyMeasurable p)

/-- The regularized weighted functions converge in their actual Lp norm. -/
theorem section5_linfty_regularization_tendsto_eLpNorm
    (d : ℕ) (v : E d → ℝ) (hv : Continuous v) (hc : HasCompactSupport v)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    Tendsto (fun δ : ℝ => eLpNorm (fun x => Real.sqrt (‖x‖ ^ 2 + δ ^ 2) * v x) p volume)
      (𝓝 0) (𝓝 (eLpNorm (fun x => ‖x‖ * v x) p volume)) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  have hf (δ : ℝ) : MemLp (fun x : E d => Real.sqrt (‖x‖ ^ 2 + δ ^ 2) * v x) p volume :=
    (((continuous_norm.pow 2).add continuous_const).sqrt.mul hv).memLp_of_hasCompactSupport hc.mul_left
  have hg : MemLp (fun x : E d => ‖x‖ * v x) p volume :=
    (continuous_norm.mul hv).memLp_of_hasCompactSupport hc.mul_left
  have hlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun δ : ℝ => fun x : E d => Real.sqrt (‖x‖ ^ 2 + δ ^ 2) * v x) hf
    (fun x => ‖x‖ * v x) hg).mpr
      (section5_linfty_regularization_tendsto_eLpNorm_zero d v p (hv.memLp_of_hasCompactSupport hc))
  simpa only [Lp.enorm_toLp] using hlim.enorm

/-- Scalar regularization of the weighted Sobolev test has a uniform derivative bound. -/
theorem section5_linfty_regularized_product_derivative
    (d : ℕ) (v : E d → ℝ) (hv : ContDiff ℝ 1 v)
    (δ : ℝ) (hδ : δ ≠ 0) (x : E d) :
    ‖fderiv ℝ (fun y => Real.sqrt (‖y‖ ^ 2 + δ ^ 2) * v y) x‖ ≤
      |v x| + (‖x‖ * ‖fderiv ℝ v x‖ + |δ| * ‖fderiv ℝ v x‖) := by
  have hr : ContDiff ℝ 1 (fun y : E d => Real.sqrt (‖y‖ ^ 2 + δ ^ 2)) :=
    (section5_linfty_regularized_radius_contDiff d δ hδ).of_le (by simp)
  rw [fderiv_fun_mul (hr.differentiable_one x) (hv.differentiable_one x)]
  calc
    ‖Real.sqrt (‖x‖ ^ 2 + δ ^ 2) • fderiv ℝ v x +
        v x • fderiv ℝ (fun y : E d => Real.sqrt (‖y‖ ^ 2 + δ ^ 2)) x‖ ≤
      ‖Real.sqrt (‖x‖ ^ 2 + δ ^ 2) • fderiv ℝ v x‖ +
        ‖v x • fderiv ℝ (fun y : E d => Real.sqrt (‖y‖ ^ 2 + δ ^ 2)) x‖ := norm_add_le _ _
    _ ≤ (‖x‖ + |δ|) * ‖fderiv ℝ v x‖ + |v x| * 1 := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
      exact add_le_add
        (mul_le_mul_of_nonneg_right
          (section5_linfty_regularized_radius_bounds ‖x‖ δ (norm_nonneg x)).2 (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (section5_linfty_regularized_radius_derivative d δ hδ x) (abs_nonneg _))
    _ = _ := by ring



end PaperFormalization.Internal

end
