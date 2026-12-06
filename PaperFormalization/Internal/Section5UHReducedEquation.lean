module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp

/-! # Section 5 reduced data bounds (Lemma 5.5): Equation lemmas -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

theorem section5_rd_integrable_fderiv_apply {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : Integrable F (volume.restrict S)) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun t => fderiv ℝ ψ t (F t)) (volume.restrict S) := by
  have hcont : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support (hc.fderiv ℝ)
  refine Integrable.mono' (hF.norm.const_mul C) ?_ (ae_of_all _ fun t => ?_)
  · have h1 : AEStronglyMeasurable (fderiv ℝ ψ) (volume.restrict S) := hcont.aestronglyMeasurable
    exact ContinuousLinearMap.aestronglyMeasurable_comp₂
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) h1 hF.aestronglyMeasurable
  · exact ((fderiv ℝ ψ t).le_opNorm (F t)).trans
      (mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _))

theorem section5_rd_integrable_mul_test {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f (volume.restrict S)) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun t => f t * ψ t) (volume.restrict S) := by
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hc
  refine Integrable.mono' (hf.norm.mul_const C) ?_ (ae_of_all _ fun t => ?_)
  · exact hf.aestronglyMeasurable.mul hψ.aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)

theorem section5_rd_fderiv_eq_zero_of_notMem {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∉ tsupport ψ) : fderiv ℝ ψ t = 0 := by
  have h : fderiv ℝ ψ t = fderiv ℝ (0 : EuclideanSpace ℝ (Fin d) → ℝ) t :=
    (notMem_tsupport_iff_eventuallyEq.1 ht).fderiv_eq (𝕜 := ℝ)
  rw [h]; simp

theorem section5_rd_equation_transfer {d : ℕ} (R ε μ γ : ℝ) (hR : 0 < R) (hμ : 0 < μ)
    (b w1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (Db w2 F₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hw1 : w1 =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2))] b)
    (hw2 : w2 =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2))] Db)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hsupp : tsupport ψ ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2))
    (hEq : (∫ t, fderiv ℝ ψ t ((ε + μ * ‖t‖ ^ 2) • Db t - F₀ t)
        ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) R)) +
      (∫ t, (2 * γ⁻¹ * b t + G₀ t) * ψ t
        ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) R)) = 0) :
    (∫ t, fderiv ℝ ψ t ((ε / μ + 1 * ‖t‖ ^ 2) • w2 t - μ⁻¹ • F₀ t)
        ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2))) +
      (∫ t, (2 * (μ * γ)⁻¹ * w1 t + μ⁻¹ * G₀ t) * ψ t
        ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2))) = 0 := by
  have hsub : ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2) ⊆ ball 0 R :=
    ball_subset_ball (by linarith)
  have hm : MeasurableSet (ball (0 : EuclideanSpace ℝ (Fin d)) R) := measurableSet_ball
  have e1 : (∫ t, fderiv ℝ ψ t ((ε / μ + 1 * ‖t‖ ^ 2) • w2 t - μ⁻¹ • F₀ t)
        ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2))) =
      μ⁻¹ * ∫ t, fderiv ℝ ψ t ((ε + μ * ‖t‖ ^ 2) • Db t - F₀ t)
        ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
    have h0 : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R \ ball 0 (R / 2),
        μ⁻¹ * fderiv ℝ ψ t ((ε + μ * ‖t‖ ^ 2) • Db t - F₀ t) = 0 := by
      intro t ht
      rw [section5_rd_fderiv_eq_zero_of_notMem ψ (fun h => ht.2 (hsupp h))]
      simp
    rw [← integral_const_mul, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm hsub h0]
    refine integral_congr_ae ?_
    filter_upwards [hw2] with t ht
    rw [ht]
    have : (ε / μ + 1 * ‖t‖ ^ 2) • Db t - μ⁻¹ • F₀ t =
        μ⁻¹ • ((ε + μ * ‖t‖ ^ 2) • Db t - F₀ t) := by
      rw [smul_sub, smul_smul]
      congr 2
      field_simp
    rw [this, map_smul, smul_eq_mul]
  have e2 : (∫ t, (2 * (μ * γ)⁻¹ * w1 t + μ⁻¹ * G₀ t) * ψ t
        ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2))) =
      μ⁻¹ * ∫ t, (2 * γ⁻¹ * b t + G₀ t) * ψ t
        ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
    have h0 : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R \ ball 0 (R / 2),
        μ⁻¹ * ((2 * γ⁻¹ * b t + G₀ t) * ψ t) = 0 := by
      intro t ht
      rw [image_eq_zero_of_notMem_tsupport (fun h => ht.2 (hsupp h))]
      simp
    rw [← integral_const_mul, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm hsub h0]
    refine integral_congr_ae ?_
    filter_upwards [hw1] with t ht
    rw [ht]
    field_simp
  rw [e1, e2, ← mul_add, hEq, mul_zero]

theorem section5_rd_integrable_smul_bdd {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : EuclideanSpace ℝ (Fin d) → V} (hf : Integrable f ν)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (hc : Continuous c) (C : ℝ)
    (hbd : ∀ᵐ t ∂ν, |c t| ≤ C) :
    Integrable (fun t => c t • f t) ν := by
  refine Integrable.mono' (hf.norm.const_mul C) (hc.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  filter_upwards [hbd] with t ht
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

end PaperFormalization.Internal
