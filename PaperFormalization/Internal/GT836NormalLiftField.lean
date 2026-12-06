module

public import PaperFormalization.Internal.GT836NormalLiftKernelFormula
public import PaperFormalization.Internal.GT836NormalLiftJetFormula
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Explicit derivative field of the variable-scale normal jet -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff Convolution

namespace PaperFormalization.Internal

variable {d : ℕ}

/-- The explicit derivative field of the variable-scale normal jet. -/
@[expose] noncomputable def gt836_normalField {d : ℕ} (ρ h : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) × ℝ →L[ℝ] ℝ :=
  (SignType.sign p.2 : ℝ) •
      (gt836_kernelAverage (fderiv ℝ ρ) h |p.2| p.1).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ) +
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).smulRight
      (gt836_kernelAverage (fun u => ρ u - gt836_scaleKernelGenerator ρ u) h |p.2| p.1)


theorem gt836_kernelAverage_sub_generator
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Continuous h)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    gt836_kernelAverage (fun u => ρ u - gt836_scaleKernelGenerator ρ u) h s y =
      gt836_mollify ρ h s y - gt836_kernelAverage (gt836_scaleKernelGenerator ρ) h s y := by
  have hκ := gt836_scaleKernelGenerator_contDiff_compact hρ hc
  have h1 := gt836_kernelAverage_integrable hρ.continuous hc hh s y
  have h2 := gt836_kernelAverage_integrable hκ.1.continuous hκ.2 hh s y
  have hM : gt836_mollify ρ h s y = gt836_kernelAverage ρ h s y := by
    unfold gt836_mollify gt836_kernelAverage
    congr 1
    funext u
    simp only [smul_eq_mul]
    ring
  rw [hM]
  unfold gt836_kernelAverage
  rw [← integral_sub h1 h2]
  congr 1
  funext u
  simp only [smul_eq_mul]
  ring

theorem gt836_normalJet_fderiv_eq_normalField
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ z, 0 ≤ ρ z) (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1)
    (hm : (∫ z, ρ z) = 1)
    {β K : ℝ≥0} (hβ : 0 < β)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : HolderWith K β h)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    fderiv ℝ (gt836_normalJet ρ h) p = gt836_normalField ρ h p := by
  have hhc := hh.continuous hβ
  rcases p with ⟨y, t⟩
  by_cases ht : t = 0
  · subst ht
    rw [(gt836_normalJet_hasFDerivAt hρ.continuous hc hn hs hm hβ hh y).fderiv]
    have h0 : gt836_kernelAverage (fun u => ρ u - gt836_scaleKernelGenerator ρ u) h 0 y =
        h y := by
      rw [gt836_kernelAverage_sub_generator hρ hc hhc, gt836_mollify_zero_scale hm,
        gt836_kernelAverage_zero, gt836_scaleKernelGenerator_integral_zero hρ hc,
        smul_zero, sub_zero]
    simp [gt836_normalField, h0]
  · refine ContinuousLinearMap.ext fun z => ?_
    have hpos : 0 < |t| := abs_pos.mpr ht
    rw [gt836_normalJet_fderiv_formula hρ hc hs hhc ht y z,
      gt836_mollify_fderiv_eq_kernelAverage hρ hc hhc hpos.ne' y,
      gt836_mollify_scale_deriv_eq_kernelAverage hρ hs hhc hpos y]
    simp only [gt836_normalField, gt836_kernelAverage_sub_generator hρ hc hhc,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    have h1 : t * |t|⁻¹ = (SignType.sign t : ℝ) := by
      calc
        t * |t|⁻¹ = ((SignType.sign t : ℝ) * |t|) * |t|⁻¹ := by rw [sign_mul_abs]
        _ = (SignType.sign t : ℝ) := by rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
    have h2 : t * (SignType.sign t : ℝ) = |t| := self_mul_sign t
    have h3 : |t| * |t|⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    linear_combination (gt836_kernelAverage (fderiv ℝ ρ) h |t| y z.1) * h1 +
      (-(|t|⁻¹) * gt836_kernelAverage (gt836_scaleKernelGenerator ρ) h |t| y * z.2) * h2 -
      (gt836_kernelAverage (gt836_scaleKernelGenerator ρ) h |t| y * z.2) * h3

end PaperFormalization.Internal

end
