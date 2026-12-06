module

public import PaperFormalization.Internal.GT836NormalLiftField
public import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Ring

/-! # Size bounds for the explicit derivative field -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff Convolution

namespace PaperFormalization.Internal

variable {d : ℕ}

/-- The fixed kernel mass controlling the explicit derivative field. -/
@[expose] noncomputable def gt836_normalFieldMass {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ u, ‖fderiv ℝ ρ u‖) + ∫ u, ‖ρ u - gt836_scaleKernelGenerator ρ u‖

theorem gt836_normalFieldMass_nonneg (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ gt836_normalFieldMass ρ :=
  add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)

theorem gt836_abs_sign_le_one (t : ℝ) : |(SignType.sign t : ℝ)| ≤ 1 := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · simp [sign_neg ht]
  · simp [ht]
  · simp [sign_pos ht]

theorem gt836_signed_comp_fst_norm_le (t : ℝ)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ‖(SignType.sign t : ℝ) • A.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ)‖ ≤
      ‖A‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  calc
    |(SignType.sign t : ℝ)| *
        ‖A.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ)‖ ≤
        1 * (‖A‖ * 1) := by
      apply mul_le_mul (gt836_abs_sign_le_one t) _ (norm_nonneg _) zero_le_one
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le _ _ _) (norm_nonneg _))
    _ = ‖A‖ := by ring

theorem gt836_snd_smulRight_norm_le (c : ℝ) :
    ‖(ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).smulRight c‖ ≤ |c| := by
  rw [ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
  calc
    ‖ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ‖ * |c| ≤ 1 * |c| :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_snd_le _ _ _) (abs_nonneg _)
    _ = |c| := one_mul _

theorem gt836_normalField_norm_le
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hB : ∀ y, |h y| ≤ B)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    ‖gt836_normalField ρ h p‖ ≤ B * gt836_normalFieldMass ρ := by
  have hκ := gt836_scaleKernelGenerator_contDiff_compact hρ hc
  have hD : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv (by simp)
  have hψ : Continuous (fun u => ρ u - gt836_scaleKernelGenerator ρ u) :=
    hρ.continuous.sub hκ.1.continuous
  have hψc : HasCompactSupport (fun u => ρ u - gt836_scaleKernelGenerator ρ u) :=
    hc.sub hκ.2
  have h1 := gt836_kernelAverage_norm_le hD (hc.fderiv ℝ) hB |p.2| p.1
  have h2 := gt836_kernelAverage_norm_le hψ hψc hB |p.2| p.1
  rw [Real.norm_eq_abs] at h2
  calc
    ‖gt836_normalField ρ h p‖ ≤ _ := norm_add_le _ _
    _ ≤ ‖gt836_kernelAverage (fderiv ℝ ρ) h |p.2| p.1‖ +
        |gt836_kernelAverage (fun u => ρ u - gt836_scaleKernelGenerator ρ u) h |p.2| p.1| :=
      add_le_add (gt836_signed_comp_fst_norm_le _ _) (gt836_snd_smulRight_norm_le _)
    _ ≤ B * (∫ u, ‖fderiv ℝ ρ u‖) + B * ∫ u, ‖ρ u - gt836_scaleKernelGenerator ρ u‖ :=
      add_le_add h1 h2
    _ = B * gt836_normalFieldMass ρ := by rw [gt836_normalFieldMass, mul_add]


/-- Real-inequality form of a global Hölder bound. -/
theorem gt836_holderWith_of_norm_le {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {C β : ℝ≥0} {f : X → Y}
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ (β : ℝ)) : HolderWith C β f := by
  intro x y
  calc
    edist (f x) (f y) = ENNReal.ofReal ‖f x - f y‖ := by rw [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal ((C : ℝ) * ‖x - y‖ ^ (β : ℝ)) := ENNReal.ofReal_le_ofReal (hf x y)
    _ = (C : ℝ≥0∞) * edist x y ^ (β : ℝ) := by
      rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        edist_dist, dist_eq_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) β.coe_nonneg]

end PaperFormalization.Internal

end
