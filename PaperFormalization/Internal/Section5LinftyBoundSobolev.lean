module

public import PaperFormalization.Internal.Section5LinftyBoundRegularization
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # The critical weighted Sobolev estimate from scalar regularization -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal ContDiff Topology
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))

private theorem section5_linfty_eLpNorm_two_sq
    (d : ℕ) (f : E d → ℝ) (hf : MemLp f 2 volume) :
    (eLpNorm f 2 volume).toReal ^ 2 = ∫ x, f x ^ 2 := by
  rw [← Lp.norm_toLp f hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [Real.inner_apply, hx, pow_two]

/-- The compact-C¹ Hardy estimate in L² seminorm form. -/
theorem section5_linfty_smooth_hardy_eLpNorm
    (d : ℕ) (hd : 1 ≤ d) (v : E d → ℝ)
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    eLpNorm v 2 volume ≤ 2 * eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume := by
  have hgcont : Continuous (fun x => ‖x‖ * ‖fderiv ℝ v x‖) :=
    continuous_norm.mul (hv.continuous_fderiv one_ne_zero).norm
  have hgcompact : HasCompactSupport (fun x => ‖x‖ * ‖fderiv ℝ v x‖) :=
    ((hc.fderiv ℝ).comp_left (g := fun L : E d →L[ℝ] ℝ => ‖L‖) (norm_zero)).mul_left
  have hvLp : MemLp v 2 volume := hv.continuous.memLp_of_hasCompactSupport hc
  have hgLp : MemLp (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume :=
    hgcont.memLp_of_hasCompactSupport hgcompact
  have hnorm (x : E d) : ‖gradient v x‖ = ‖fderiv ℝ v x‖ :=
    (InnerProductSpace.toDual ℝ (E d)).symm.norm_map _
  have he := section5_linfty_smooth_hardy d hd v hv hc
  simp_rw [hnorm, ← mul_pow] at he
  rw [← section5_linfty_eLpNorm_two_sq d v hvLp,
    ← section5_linfty_eLpNorm_two_sq d _ hgLp] at he
  apply (ENNReal.toReal_le_toReal hvLp.eLpNorm_ne_top
    (ENNReal.mul_ne_top (by norm_num) hgLp.eLpNorm_ne_top)).mp
  rw [ENNReal.toReal_mul]
  norm_num only [ENNReal.toReal_ofNat]
  nlinarith only [he, ENNReal.toReal_nonneg (a := eLpNorm v 2 volume),
    ENNReal.toReal_nonneg (a := eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume)]
/-- GNS applied to the actual scalar regularization, with its vanishing error term. -/
theorem section5_linfty_regularized_weighted_sobolev
    (d : ℕ) (hd : 3 ≤ d) (v : E d → ℝ)
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    (q : ℝ≥0) (hq : (q : ℝ)⁻¹ = (2 : ℝ)⁻¹ - (d : ℝ)⁻¹)
    (δ : ℝ) (hδ : δ ≠ 0) :
    eLpNorm (fun x => Real.sqrt (‖x‖ ^ 2 + δ ^ 2) * v x) q volume ≤
      eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (E d)) 2 *
        (eLpNorm v 2 volume + (eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume +
          ENNReal.ofReal |δ| * eLpNorm (fderiv ℝ v) 2 volume)) := by
  have hr : ContDiff ℝ 1 (fun x : E d => Real.sqrt (‖x‖ ^ 2 + δ ^ 2)) :=
    (section5_linfty_regularized_radius_contDiff d δ hδ).of_le (by simp)
  have hw := hr.mul hv
  have hs := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure (E d)) hw
    (hc.mul_left) (p := 2) (p' := q) (by norm_num)
    (by simpa using (show 0 < d by omega)) (by simpa using hq)
  apply hs.trans
  apply mul_le_mul_right
  calc
    eLpNorm (fderiv ℝ (fun x => Real.sqrt (‖x‖ ^ 2 + δ ^ 2) * v x)) 2 volume ≤
        eLpNorm (fun x => |v x| + (‖x‖ * ‖fderiv ℝ v x‖ + |δ| * ‖fderiv ℝ v x‖)) 2 volume :=
      eLpNorm_mono_real (hw.continuous_fderiv one_ne_zero).aestronglyMeasurable
        (section5_linfty_regularized_product_derivative d v hv δ hδ)
    _ ≤ eLpNorm (fun x => |v x|) 2 volume +
        eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖ + |δ| * ‖fderiv ℝ v x‖) 2 volume :=
      eLpNorm_add_le (p := (2 : ℝ≥0∞)) (by norm_num)
    _ ≤ eLpNorm (fun x => |v x|) 2 volume +
        (eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume +
          eLpNorm (fun x => |δ| * ‖fderiv ℝ v x‖) 2 volume) := by
      exact add_le_add le_rfl (eLpNorm_add_le (p := (2 : ℝ≥0∞)) (μ := volume)
        (f := fun x : E d => ‖x‖ * ‖fderiv ℝ v x‖)
        (g := fun x : E d => |δ| * ‖fderiv ℝ v x‖) (by norm_num))
    _ = _ := by
      have h₁ : eLpNorm (fun x => |v x|) 2 volume = eLpNorm v 2 volume := by
        simpa only [Real.norm_eq_abs] using eLpNorm_norm v hv.continuous.aestronglyMeasurable
      have h₂ : eLpNorm (fun x => |δ| * ‖fderiv ℝ v x‖) 2 volume =
          ENNReal.ofReal |δ| * eLpNorm (fderiv ℝ v) 2 volume := by
        change eLpNorm (|δ| • (fun x => ‖fderiv ℝ v x‖)) 2 volume = _
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_abs,
          eLpNorm_norm (fderiv ℝ v) (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable]
      rw [h₁, h₂]

/-- Letting the scalar regularization tend to zero gives the weighted critical estimate. -/
theorem section5_linfty_weighted_sobolev_of_regularization
    (d : ℕ) (hd : 3 ≤ d) (v : E d → ℝ)
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    (q : ℝ≥0) (hq1 : 1 ≤ q)
    (hq : (q : ℝ)⁻¹ = (2 : ℝ)⁻¹ - (d : ℝ)⁻¹) :
    eLpNorm (fun x => ‖x‖ * v x) q volume ≤
      eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (E d)) 2 *
        (eLpNorm v 2 volume + eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume) := by
  have hD : MemLp (fderiv ℝ v) 2 volume :=
    (hv.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have herror : Tendsto (fun δ : ℝ => ENNReal.ofReal |δ| * eLpNorm (fderiv ℝ v) 2 volume)
      (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero, ENNReal.ofReal_zero, zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (continuous_abs.tendsto (0 : ℝ)))
        (Or.inr hD.eLpNorm_ne_top)
  have hright : Tendsto (fun δ : ℝ =>
      (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (E d)) 2 : ℝ≥0∞) *
        (eLpNorm v 2 volume + (eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume +
          ENNReal.ofReal |δ| * eLpNorm (fderiv ℝ v) 2 volume)))
      (𝓝 0) (𝓝 ((eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (E d)) 2 : ℝ≥0∞) *
        (eLpNorm v 2 volume + eLpNorm (fun x => ‖x‖ * ‖fderiv ℝ v x‖) 2 volume))) := by
    simpa only [add_zero] using ENNReal.Tendsto.const_mul
      (tendsto_const_nhds.add (tendsto_const_nhds.add herror)) (Or.inr ENNReal.coe_ne_top)
  have hleft := section5_linfty_regularization_tendsto_eLpNorm d v hv.continuous hc q
    (by exact_mod_cast hq1)
  apply le_of_tendsto_of_tendsto
    (hleft.mono_left (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    (hright.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact section5_linfty_regularized_weighted_sobolev d hd v hv hc q hq δ (ne_of_gt hδ)



/-- In dimensions at least three, the weighted critical Sobolev norm is controlled
by the weighted gradient alone, with a positive constant chosen before the test. -/
theorem section5_linfty_exists_smooth_weighted_sobolev
    (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (v : E d → ℝ),
      ContDiff ℝ 1 v → HasCompactSupport v →
      eLpNorm (fun x => ‖x‖ * v x) ((2 * d / (d - 2) : ℝ≥0) : ℝ≥0∞) volume ≤
        C * eLpNorm (fun x => ‖x‖ * ‖gradient v x‖) 2 volume := by
  let S := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (E d)) 2
  refine ⟨3 * S + 1, by positivity, ?_⟩
  intro v hv hc
  have hd2 : (2 : ℝ≥0) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hdR : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hq : (((2 : ℝ≥0) * d / (d - 2) : ℝ≥0) : ℝ)⁻¹ =
      (2 : ℝ)⁻¹ - (d : ℝ)⁻¹ := by
    rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hd2]
    push_cast
    field_simp
  have hq1 : (1 : ℝ≥0) ≤ (2 : ℝ≥0) * d / (d - 2) := by
    have hden : 0 < (d : ℝ≥0) - 2 := tsub_pos_iff_lt.mpr (by exact_mod_cast hdR)
    apply (le_div_iff₀ hden).2
    simp only [one_mul]
    exact (tsub_le_self).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hs := section5_linfty_weighted_sobolev_of_regularization d hd v hv hc _ hq1 hq
  have hh := section5_linfty_smooth_hardy_eLpNorm d (by omega) v hv hc
  have hg (x : E d) : ‖fderiv ℝ v x‖ = ‖gradient v x‖ :=
    ((InnerProductSpace.toDual ℝ (E d)).symm.norm_map _).symm
  simp_rw [hg] at hs hh
  calc
    eLpNorm (fun x => ‖x‖ * v x) ((2 * d / (d - 2) : ℝ≥0) : ℝ≥0∞) volume ≤
        (S : ℝ≥0∞) * (eLpNorm v 2 volume +
          eLpNorm (fun x => ‖x‖ * ‖gradient v x‖) 2 volume) := hs
    _ ≤ (S : ℝ≥0∞) * (2 * eLpNorm (fun x => ‖x‖ * ‖gradient v x‖) 2 volume +
          eLpNorm (fun x => ‖x‖ * ‖gradient v x‖) 2 volume) := by gcongr
    _ = ((3 * S : ℝ≥0) : ℝ≥0∞) *
          eLpNorm (fun x => ‖x‖ * ‖gradient v x‖) 2 volume := by push_cast; ring
    _ ≤ ((3 * S + 1 : ℝ≥0) : ℝ≥0∞) *
          eLpNorm (fun x => ‖x‖ * ‖gradient v x‖) 2 volume := by gcongr; exact le_add_of_nonneg_right zero_le_one



end PaperFormalization.Internal

end
