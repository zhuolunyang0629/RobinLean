module

public import PaperFormalization.Internal.GT836NormalLiftFieldBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Global Hölder bound for the normal-jet derivative field -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff Convolution

namespace PaperFormalization.Internal

variable {d : ℕ}

/-- The explicit field is globally Hölder with a constant linear in the data constant. -/
theorem gt836_normalField_holder_bound
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1)
    {β K : ℝ≥0} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : HolderWith K β h)
    (p q : EuclideanSpace ℝ (Fin d) × ℝ) :
    ‖gt836_normalField ρ h p - gt836_normalField ρ h q‖ ≤
      K * (2 * gt836_normalFieldMass ρ) * ‖p - q‖ ^ (β : ℝ) := by
  set δ := ‖p - q‖ with hδ
  have hy : ‖p.1 - q.1‖ ≤ δ := by simpa only [Prod.fst_sub] using norm_fst_le (p - q)
  have ht : |p.2 - q.2| ≤ δ := by
    simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (p - q)
  have habs : |(|p.2| - |q.2|)| ≤ δ := (abs_abs_sub_abs_le_abs_sub _ _).trans ht
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have htwo : (2 : ℝ) ^ (β : ℝ) ≤ 2 := by
    have hβ1r : (β : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hβ1
    have ht2 := Real.rpow_le_rpow_of_exponent_le
      (x := (2 : ℝ)) (y := (β : ℝ)) (z := (1 : ℝ)) (by norm_num) hβ1r
    simpa only [Real.rpow_one] using ht2
  have hpow2 : (‖p.1 - q.1‖ + |(|p.2| - |q.2|)|) ^ (β : ℝ) ≤ 2 * δ ^ (β : ℝ) := by
    calc
      (‖p.1 - q.1‖ + |(|p.2| - |q.2|)|) ^ (β : ℝ) ≤ (2 * δ) ^ (β : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith only [hy, habs]) β.coe_nonneg
      _ = (2 : ℝ) ^ (β : ℝ) * δ ^ (β : ℝ) := Real.mul_rpow (by norm_num) hδ0
      _ ≤ 2 * δ ^ (β : ℝ) :=
        mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hδ0 _)
  have hκ := gt836_scaleKernelGenerator_contDiff_compact hρ hc
  have hD : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv (by simp)
  have hDs : ∀ u, fderiv ℝ ρ u ≠ 0 → ‖u‖ ≤ 1 := gt836_fderiv_kernel_support hs
  have hψ : Continuous (fun u => ρ u - gt836_scaleKernelGenerator ρ u) :=
    hρ.continuous.sub hκ.1.continuous
  have hψc : HasCompactSupport (fun u => ρ u - gt836_scaleKernelGenerator ρ u) :=
    hc.sub hκ.2
  have hψs : ∀ u, ρ u - gt836_scaleKernelGenerator ρ u ≠ 0 → ‖u‖ ≤ 1 := by
    intro u hu
    by_contra hlt
    apply hu
    have h0 : ρ u = 0 := by
      by_contra h0
      exact hlt (hs u h0)
    have h1 : gt836_scaleKernelGenerator ρ u = 0 := by
      by_contra h1
      exact hlt (gt836_scaleKernelGenerator_support hs u h1)
    rw [h0, h1, sub_zero]
  have hDint : (∫ u, fderiv ℝ ρ u) = 0 :=
    (gt836_kernel_derivative_integral (hρ.of_le (by simp)) hc).2
  set m₁ := ∫ u, ‖fderiv ℝ ρ u‖ with hm₁
  set m₂ := ∫ u, ‖ρ u - gt836_scaleKernelGenerator ρ u‖ with hm₂
  have hm₁0 : 0 ≤ m₁ := integral_nonneg fun _ => norm_nonneg _
  have hm₂0 : 0 ≤ m₂ := integral_nonneg fun _ => norm_nonneg _
  set A := gt836_kernelAverage (fderiv ℝ ρ) h |p.2| p.1 with hA
  set A' := gt836_kernelAverage (fderiv ℝ ρ) h |q.2| q.1 with hA'
  set c := gt836_kernelAverage (fun u => ρ u - gt836_scaleKernelGenerator ρ u) h |p.2| p.1
    with hcdef
  set c' := gt836_kernelAverage (fun u => ρ u - gt836_scaleKernelGenerator ρ u) h |q.2| q.1
    with hc'def
  set σ : ℝ := (SignType.sign p.2 : ℝ) with hσ
  set σ' : ℝ := (SignType.sign q.2 : ℝ) with hσ'
  have hsecond : |c - c'| ≤ K * (2 * δ ^ (β : ℝ)) * m₂ := by
    have hb := gt836_kernelAverage_holder_bound hψ hψc hψs hβ hh |p.2| |q.2| p.1 q.1
    rw [Real.norm_eq_abs] at hb
    refine hb.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 K.coe_nonneg) hm₂0
  have hzero (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
      ‖gt836_kernelAverage (fderiv ℝ ρ) h |t| y‖ ≤ K * |t| ^ (β : ℝ) * m₁ := by
    have hb := gt836_kernelAverage_holder_bound hD (hc.fderiv ℝ) hDs hβ hh |t| 0 y y
    rw [gt836_kernelAverage_zero, hDint, smul_zero, sub_zero, sub_self, norm_zero,
      zero_add, sub_zero, abs_abs] at hb
    exact hb
  have hfirst : ‖σ • A - σ' • A'‖ ≤ K * (2 * δ ^ (β : ℝ)) * m₁ := by
    by_cases hpq : 0 < p.2 * q.2
    · have hσeq : σ = σ' := by
        rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [hσ, hσ', sign_pos h1, sign_pos h2]
        · simp only [hσ, hσ', sign_neg h1, sign_neg h2]
      rw [hσeq, ← smul_sub, norm_smul, Real.norm_eq_abs]
      have hb := gt836_kernelAverage_holder_bound hD (hc.fderiv ℝ) hDs hβ hh |p.2| |q.2| p.1 q.1
      calc
        |σ'| * ‖A - A'‖ ≤ 1 * ‖A - A'‖ :=
          mul_le_mul_of_nonneg_right (gt836_abs_sign_le_one _) (norm_nonneg _)
        _ = ‖A - A'‖ := one_mul _
        _ ≤ K * (‖p.1 - q.1‖ + |(|p.2| - |q.2|)|) ^ (β : ℝ) * m₁ := hb
        _ ≤ K * (2 * δ ^ (β : ℝ)) * m₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 K.coe_nonneg) hm₁0
    · replace hpq := not_lt.mp hpq
      have hp2 : |p.2| ≤ δ := by
        have hsq : |p.2| ≤ |p.2 - q.2| := sq_le_sq.mp (by nlinarith [sq_nonneg q.2])
        exact hsq.trans ht
      have hq2 : |q.2| ≤ δ := by
        have hsq : |q.2| ≤ |p.2 - q.2| := sq_le_sq.mp (by nlinarith [sq_nonneg p.2])
        exact hsq.trans ht
      have hAp : ‖σ • A‖ ≤ K * δ ^ (β : ℝ) * m₁ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc
          |σ| * ‖A‖ ≤ 1 * ‖A‖ :=
            mul_le_mul_of_nonneg_right (gt836_abs_sign_le_one _) (norm_nonneg _)
          _ = ‖A‖ := one_mul _
          _ ≤ K * |p.2| ^ (β : ℝ) * m₁ := hzero p.2 p.1
          _ ≤ K * δ ^ (β : ℝ) * m₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) hp2 β.coe_nonneg) K.coe_nonneg) hm₁0
      have hAq : ‖σ' • A'‖ ≤ K * δ ^ (β : ℝ) * m₁ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc
          |σ'| * ‖A'‖ ≤ 1 * ‖A'‖ :=
            mul_le_mul_of_nonneg_right (gt836_abs_sign_le_one _) (norm_nonneg _)
          _ = ‖A'‖ := one_mul _
          _ ≤ K * |q.2| ^ (β : ℝ) * m₁ := hzero q.2 q.1
          _ ≤ K * δ ^ (β : ℝ) * m₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) hq2 β.coe_nonneg) K.coe_nonneg) hm₁0
      calc
        ‖σ • A - σ' • A'‖ ≤ ‖σ • A‖ + ‖σ' • A'‖ := norm_sub_le _ _
        _ ≤ K * δ ^ (β : ℝ) * m₁ + K * δ ^ (β : ℝ) * m₁ := add_le_add hAp hAq
        _ = K * (2 * δ ^ (β : ℝ)) * m₁ := by ring
  have hsplit : gt836_normalField ρ h p - gt836_normalField ρ h q =
      (σ • A - σ' • A').comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ) +
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).smulRight (c - c') := by
    refine ContinuousLinearMap.ext fun z => ?_
    simp only [gt836_normalField, hA, hA', hcdef, hc'def, hσ, hσ',
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  rw [hsplit]
  calc
    ‖(σ • A - σ' • A').comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ) +
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).smulRight (c - c')‖ ≤
        ‖σ • A - σ' • A'‖ * 1 + 1 * |c - c'| := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le _ _ _) (norm_nonneg _))
      · rw [ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_snd_le _ _ _) (abs_nonneg _)
    _ ≤ K * (2 * δ ^ (β : ℝ)) * m₁ * 1 + 1 * (K * (2 * δ ^ (β : ℝ)) * m₂) :=
      add_le_add (mul_le_mul_of_nonneg_right hfirst zero_le_one)
        (mul_le_mul_of_nonneg_left hsecond zero_le_one)
    _ = K * (2 * gt836_normalFieldMass ρ) * δ ^ (β : ℝ) := by
      rw [gt836_normalFieldMass, ← hm₁, ← hm₂]
      ring

/-- Hence the derivative field of the normal jet is globally Hölder. -/
theorem gt836_normalJet_fderiv_holder_bound
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ z, 0 ≤ ρ z) (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1)
    (hm : (∫ z, ρ z) = 1)
    {β K : ℝ≥0} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : HolderWith K β h)
    (p q : EuclideanSpace ℝ (Fin d) × ℝ) :
    ‖fderiv ℝ (gt836_normalJet ρ h) p - fderiv ℝ (gt836_normalJet ρ h) q‖ ≤
      K * (2 * gt836_normalFieldMass ρ) * ‖p - q‖ ^ (β : ℝ) := by
  rw [gt836_normalJet_fderiv_eq_normalField hρ hc hn hs hm hβ hh,
    gt836_normalJet_fderiv_eq_normalField hρ hc hn hs hm hβ hh]
  exact gt836_normalField_holder_bound hρ hc hs hβ hβ1 hh p q

end PaperFormalization.Internal

end
