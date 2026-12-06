module

public import PaperFormalization.Internal.Section4FibreAveraging
public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Internal.Section4FibreTestDensity
public import PaperFormalization.Internal.Section4FibreWeakTests
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Section 4 fibre WeakSlicing

Countably many dense tests give a common full-measure set of fibres carrying
every one-dimensional weak derivative identity.
-/

set_option autoImplicit false
@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

namespace PaperFormalization.Internal

theorem ae_interval_weak_derivative_of_product_tests
    {m : ℕ} (B : Opens (E m)) (a b : ℝ)
    {v d : E m × ℝ → ℝ}
    (hv : Integrable v ((volume.restrict (B : Set _)).prod (volume.restrict (Ioo a b))))
    (hd : Integrable d ((volume.restrict (B : Set _)).prod (volume.restrict (Ioo a b))))
    (hw : ∀ (ψ : TestFunction B ℝ ⊤) (η : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤),
      (∫ q, ψ q.1 * η q.2 * d q
        ∂((volume.restrict (B : Set _)).prod (volume.restrict (Ioo a b)))) =
      -(∫ q, ψ q.1 *
        (TestFunction.lineDerivCLM ℝ 1 η : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) q.2 * v q
        ∂((volume.restrict (B : Set _)).prod (volume.restrict (Ioo a b))))) :
    ∀ᵐ t ∂volume.restrict (B : Set _),
      IntegrableOn (fun z => v (t, z)) (Ioo a b) ∧
      IntegrableOn (fun z => d (t, z)) (Ioo a b) ∧
      ∀ η : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤,
        (∫ z in Ioo a b,
          (TestFunction.lineDerivCLM ℝ 1 η : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) z * v (t, z) + η z * d (t, z)) = 0 := by
  let μ : Measure (E m) := volume.restrict (B : Set _)
  let ν : Measure ℝ := volume.restrict (Ioo a b)
  let I : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let D (η : TestFunction I ℝ ⊤) : TestFunction I ℝ ⊤ := TestFunction.lineDerivCLM ℝ 1 η
  let H (η : TestFunction I ℝ ⊤) : E m × ℝ → ℝ :=
    fun q => D η q.2 * v q + η q.2 * d q
  have hH (η : TestFunction I ℝ ⊤) : Integrable (H η) (μ.prod ν) := by
    have h₁ := hv.bdd_mul ((D η).continuous.comp continuous_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q =>
        (D η : BoundedContinuousFunction ℝ ℝ).norm_coe_le_norm q.2)
    have h₂ := hd.bdd_mul (η.continuous.comp continuous_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q =>
        (η : BoundedContinuousFunction ℝ ℝ).norm_coe_le_norm q.2)
    exact h₁.add h₂
  have hηzero (η : TestFunction I ℝ ⊤) :
      ∀ᵐ t ∂μ, (∫ z, H η (t, z) ∂ν) = 0 := by
    let F : E m → ℝ := fun t => ∫ z, H η (t, z) ∂ν
    have hF : Integrable F μ := (hH η).integral_prod_left
    have h := B.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hF.locallyIntegrable.locallyIntegrableOn (B : Set _)) ?_
    · filter_upwards [h, ae_restrict_mem B.isOpen.measurableSet] with t ht htB
      exact ht htB
    · intro g hg hgc hgs
      let ψ : TestFunction B ℝ ⊤ := ⟨g, hg, hgc, hgs⟩
      have hweight : Integrable (fun q => ψ q.1 * H η q) (μ.prod ν) :=
        (hH η).bdd_mul (ψ.continuous.comp continuous_fst).aestronglyMeasurable
          (Filter.Eventually.of_forall fun q =>
            (ψ : BoundedContinuousFunction (E m) ℝ).norm_coe_le_norm q.1)
      have h₁ : Integrable (fun q => ψ q.1 * D η q.2 * v q) (μ.prod ν) :=
        (hv.bdd_mul ((D η).continuous.comp continuous_snd).aestronglyMeasurable
          (Filter.Eventually.of_forall fun q =>
            (D η : BoundedContinuousFunction ℝ ℝ).norm_coe_le_norm q.2)).bdd_mul
          (ψ.continuous.comp continuous_fst).aestronglyMeasurable
          (Filter.Eventually.of_forall fun q =>
            (ψ : BoundedContinuousFunction (E m) ℝ).norm_coe_le_norm q.1) |>.congr
          (Filter.Eventually.of_forall fun q => (mul_assoc _ _ _).symm)
      have h₂ : Integrable (fun q => ψ q.1 * η q.2 * d q) (μ.prod ν) :=
        (hd.bdd_mul (η.continuous.comp continuous_snd).aestronglyMeasurable
          (Filter.Eventually.of_forall fun q =>
            (η : BoundedContinuousFunction ℝ ℝ).norm_coe_le_norm q.2)).bdd_mul
          (ψ.continuous.comp continuous_fst).aestronglyMeasurable
          (Filter.Eventually.of_forall fun q =>
            (ψ : BoundedContinuousFunction (E m) ℝ).norm_coe_le_norm q.1) |>.congr
          (Filter.Eventually.of_forall fun q => (mul_assoc _ _ _).symm)
      have htest : (∫ q, ψ q.1 * H η q ∂(μ.prod ν)) = 0 := by
        simp only [H, mul_add, ← mul_assoc]
        rw [integral_add h₁ h₂, hw ψ η, add_neg_cancel]
      have heq := integral_prod (fun q => ψ q.1 * H η q) hweight
      simp_rw [integral_const_mul] at heq
      exact heq.symm.trans htest
  obtain ⟨η, hηdense⟩ := exists_countable_interval_tests a b
  have hseq : ∀ᵐ t ∂μ, ∀ k : ℕ, (∫ z, H (η k) (t, z) ∂ν) = 0 :=
    (ae_all_iff).2 (fun k => hηzero (η k))
  filter_upwards [hv.prod_right_ae, hd.prod_right_ae, hseq] with t hvt hdt ht
  refine ⟨hvt, hdt, ?_⟩
  exact interval_test_pairing_zero_of_dense η hηdense hvt hdt ht

end PaperFormalization.Internal
