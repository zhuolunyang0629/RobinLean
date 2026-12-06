module

public import PaperFormalization.Internal.Section4FibreAveraging
public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Internal.Section4FibreWeakTests
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Ring

/-! # Section 4 fibre WeakAverage

The vertical average inherits the tangential weak gradient. The fundamental
lemma applied to the vertical residual replaces a cutoff sequence, using Fubini
and the L2 hypotheses.
-/

set_option autoImplicit false
@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

namespace PaperFormalization.Internal

theorem integral_prod_eq_zero_of_vertical_tests
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    (I : Opens ℝ) {H : α × ℝ → ℝ}
    (hH : Integrable H (μ.prod (volume.restrict (I : Set ℝ))))
    (hzero : ∀ η : TestFunction I ℝ ⊤,
      ∫ p, η p.2 * H p ∂(μ.prod (volume.restrict (I : Set ℝ))) = 0) :
    ∫ p, H p ∂(μ.prod (volume.restrict (I : Set ℝ))) = 0 := by
  let ν := volume.restrict (I : Set ℝ)
  let F : ℝ → ℝ := fun z => ∫ t, H (t, z) ∂μ
  have hF : Integrable F ν := hH.integral_prod_right
  have hFzero : ∀ᵐ z ∂ν, F z = 0 := by
    have h := I.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hF.locallyIntegrable.locallyIntegrableOn (I : Set ℝ)) ?_
    · filter_upwards [h, ae_restrict_mem I.isOpen.measurableSet] with z hz hzI
      exact hz hzI
    · intro g hg hgc hgs
      let η : TestFunction I ℝ ⊤ := ⟨g, hg, hgc, hgs⟩
      have hη : Integrable (fun p : α × ℝ => η p.2 * H p) (μ.prod ν) :=
        hH.bdd_mul (η.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p =>
            (η : BoundedContinuousFunction ℝ ℝ).norm_coe_le_norm p.2)
      have heq := integral_prod_symm (fun p : α × ℝ => η p.2 * H p) hη
      simp_rw [integral_const_mul] at heq
      exact heq.symm.trans (hzero η)
  rw [integral_prod_symm H hH]
  exact integral_eq_zero_of_ae hFzero

theorem has_weak_gradient_fibreAverage_of_memLp
    {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (V : E n → ℝ) (DV : E n → E n)
    (hV : MemLp V 2 (volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}))
    (hDV : MemLp DV 2 (volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}))
    (Y : Opens (E n))
    (hY : (Y : Set _) = {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε})
    (hw : Sobolev.has_weak_gradient_on Y V DV) :
    Sobolev.has_weak_gradient_on ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      (fun t : E (n - 1) => (2 * ε)⁻¹ *
        ∫ z in Ioo (-ε) ε, V (Q.symm (WithLp.toLp 2 (t, z))))
      (fun t : E (n - 1) => (2 * ε)⁻¹ •
        ∫ z in Ioo (-ε) ε, (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst) := by
  let B : Opens (E (n - 1)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let I : Opens ℝ := ⟨Ioo (-ε) ε, isOpen_Ioo⟩
  let μ : Measure (E (n - 1)) := volume.restrict (B : Set _)
  let ν : Measure ℝ := volume.restrict (I : Set _)
  let v : E (n - 1) × ℝ → ℝ := fun p => V (Q.symm (WithLp.toLp 2 p))
  let p : E (n - 1) × ℝ → E (n - 1) :=
    fun p => (Q (DV (Q.symm (WithLp.toLp 2 p)))).fst
  have hYe : Y = fibreCylinder Q B I := by
    apply Opens.ext
    exact hY.trans (fibreCylinder_preimage Q R ε).symm
  rw [hYe] at hw
  have hC : MeasurableSet ((B : Set (E (n - 1))) ×ˢ (I : Set ℝ)) :=
    B.isOpen.measurableSet.prod I.isOpen.measurableSet
  have hVprod : MemLp v 2 (μ.prod ν) := by
    rw [Measure.prod_restrict]
    apply (memLp_fibreCoordinateEquiv_iff Q hC v).2
    simp only [B, I, Opens.coe_mk]
    rw [fibreCylinder_preimage]
    simpa [v, Function.comp_def, fibreCoordinateEquiv] using hV
  have hDVprod : MemLp
      (fun p : E (n - 1) × ℝ => DV (Q.symm (WithLp.toLp 2 p))) 2 (μ.prod ν) := by
    rw [Measure.prod_restrict]
    apply (memLp_fibreCoordinateEquiv_iff Q hC _).2
    simp only [B, I, Opens.coe_mk]
    rw [fibreCylinder_preimage]
    simpa [Function.comp_def, fibreCoordinateEquiv] using hDV
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have : IsFiniteMeasure ν := by dsimp [ν, I]; infer_instance
  have hv : Integrable v (μ.prod ν) := hVprod.integrable (by norm_num)
  have hp : Integrable p (μ.prod ν) := by
    exact (hDVprod.continuousLinearMap_comp
      Q.toContinuousLinearEquiv.toContinuousLinearMap).prodLp_fst.integrable (by norm_num)
  have havg := memLp_fibreAverages_of_memLp Q hR hε V DV hV hDV
  refine ⟨IntegrableOn.locallyIntegrableOn (havg.1.integrable (by norm_num)),
    IntegrableOn.locallyIntegrableOn (havg.2.integrable (by norm_num)), ?_⟩
  intro w ψ
  let Dψ : TestFunction B ℝ ⊤ := TestFunction.lineDerivCLM ℝ w ψ
  let H₁ : E (n - 1) × ℝ → ℝ := fun q => ψ q.1 * inner ℝ w (p q)
  let H₂ : E (n - 1) × ℝ → ℝ := fun q => Dψ q.1 * v q
  have hH₁ : Integrable H₁ (μ.prod ν) :=
    (hp.const_inner w).bdd_mul (ψ.continuous.comp continuous_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q =>
        (ψ : BoundedContinuousFunction (E (n - 1)) ℝ).norm_coe_le_norm q.1)
  have hH₂ : Integrable H₂ (μ.prod ν) :=
    hv.bdd_mul (Dψ.continuous.comp continuous_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q =>
        (Dψ : BoundedContinuousFunction (E (n - 1)) ℝ).norm_coe_le_norm q.1)
  have htotal : ∫ q, (H₁ + H₂) q ∂(μ.prod ν) = 0 := by
    apply integral_prod_eq_zero_of_vertical_tests I (hH₁.add hH₂)
    intro η
    have hη₁ : Integrable (fun q => η q.2 * H₁ q) (μ.prod ν) :=
      hH₁.bdd_mul (η.continuous.comp continuous_snd).aestronglyMeasurable
        (Filter.Eventually.of_forall fun q =>
          (η : BoundedContinuousFunction ℝ ℝ).norm_coe_le_norm q.2)
    have hη₂ : Integrable (fun q => η q.2 * H₂ q) (μ.prod ν) :=
      hH₂.bdd_mul (η.continuous.comp continuous_snd).aestronglyMeasurable
        (Filter.Eventually.of_forall fun q =>
          (η : BoundedContinuousFunction ℝ ℝ).norm_coe_le_norm q.2)
    have htest := fibreProductTest_weak_tangential Q hw ψ η w
    rw [← Measure.prod_restrict] at htest
    have heq₁ : (fun q => ψ q.1 * η q.2 * inner ℝ w (p q)) =
        (fun q => η q.2 * H₁ q) := by funext q; dsimp [H₁]; ring
    have heq₂ : (fun q => Dψ q.1 * η q.2 * v q) =
        (fun q => η q.2 * H₂ q) := by funext q; dsimp [H₂]; ring
    change (∫ q, ψ q.1 * η q.2 * inner ℝ w (p q) ∂(μ.prod ν)) =
      -(∫ q, Dψ q.1 * η q.2 * v q ∂(μ.prod ν)) at htest
    rw [heq₁, heq₂] at htest
    simp_rw [Pi.add_apply, mul_add]
    rw [integral_add hη₁ hη₂, htest, neg_add_cancel]
  have hbalance : (∫ q, H₁ q ∂(μ.prod ν)) = -(∫ q, H₂ q ∂(μ.prod ν)) := by
    simp only [Pi.add_apply] at htotal
    rw [integral_add hH₁ hH₂] at htotal
    exact eq_neg_of_add_eq_zero_left htotal
  have hpSlice := hp.prod_right_ae
  have hleft : (∫ q, H₁ q ∂(μ.prod ν)) =
      ∫ t, ψ t * inner ℝ w (∫ z, p (t, z) ∂ν) ∂μ := by
    rw [integral_prod _ hH₁]
    apply integral_congr_ae
    filter_upwards [hpSlice] with t ht
    dsimp [H₁]
    rw [integral_const_mul, integral_inner ht w]
  have hright : (∫ q, H₂ q ∂(μ.prod ν)) =
      ∫ t, Dψ t * (∫ z, v (t, z) ∂ν) ∂μ := by
    rw [integral_prod _ hH₂]
    simp only [H₂, integral_const_mul]
  rw [hleft, hright] at hbalance
  have hsupport (φ : TestFunction B ℝ ⊤) (f : E (n - 1) → ℝ) :
      (∫ t, φ t * f t) = ∫ t, φ t * f t ∂μ := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    simp only [φ.zero_on_compl ht, Pi.zero_apply, zero_mul]
  rw [hsupport ψ, hsupport Dψ]
  simp only [inner_smul_right]
  have heq₁ : (fun t => ψ t * ((2 * ε)⁻¹ * inner ℝ w (∫ z, p (t, z) ∂ν))) =
      (fun t => (2 * ε)⁻¹ * (ψ t * inner ℝ w (∫ z, p (t, z) ∂ν))) := by
    funext t; ring
  have heq₂ : (fun t => Dψ t * ((2 * ε)⁻¹ * ∫ z, v (t, z) ∂ν)) =
      (fun t => (2 * ε)⁻¹ * (Dψ t * ∫ z, v (t, z) ∂ν)) := by
    funext t; ring
  change (∫ t, ψ t * ((2 * ε)⁻¹ * inner ℝ w (∫ z, p (t, z) ∂ν)) ∂μ) =
    -(∫ t, Dψ t * ((2 * ε)⁻¹ * ∫ z, v (t, z) ∂ν) ∂μ)
  rw [heq₁, heq₂, integral_const_mul, integral_const_mul, hbalance, mul_neg]

end PaperFormalization.Internal
