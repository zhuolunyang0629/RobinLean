module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.HolderNorm
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section3AverageL2
public import PaperFormalization.Internal.Section4FibreMeasure
public import PaperFormalization.Internal.Section4FibreAbsoluteContinuity
public import PaperFormalization.Internal.Section4TraceFibreCoordinates
public import PaperFormalization.Internal.Section4ReducedEquationVolume
public import PaperFormalization.Internal.Section3FlatteningC1Determinants
public import PaperFormalization.Internal.Section3FlatteningC1Derivative
public import PaperFormalization.Internal.Section3TraceFibreC1Anchor
public import PaperFormalization.Internal.Section3TraceFibreC1Transport
public import PaperFormalization.Internal.Section3TraceFibreC1
public import PaperFormalization.Internal.Section3FaceIntegralC1
public import PaperFormalization.Internal.Section3AffineGeometry
public import PaperFormalization.Internal.Section3PatchGeometry
public import PaperFormalization.Internal.NormCharacterization
public import PaperFormalization.Internal.WeakGradientBasic
public import PaperFormalization.Internal.H1Restriction
public import PaperFormalization.Internal.WeakGradientCompSmooth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.DefEqTransformations

/-! # Section 3 mean control: bumps and integration by parts

Part of the proof of `section3_mean_control`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

theorem section3MC_integrable_mul_of_tsupport {d : ℕ} {U : Set (E d)} (hU : IsOpen U)
    {f k : E d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfU : tsupport f ⊆ U) (hk : ContinuousOn k U) :
    Integrable (fun t => f t * k t) := by
  have hc : Continuous (fun t => f t * k t) := by
    apply ContinuousOn.continuous_of_tsupport_subset (hf.continuousOn.mul hk) hU
    exact (tsupport_mul_subset_left).trans hfU
  exact hc.integrable_of_hasCompactSupport (hfc.mul_right)

theorem section3MC_ibp_of_tsupport {d : ℕ} {U : Set (E d)} (hU : IsOpen U)
    {f g : E d → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hfU : tsupport f ⊆ U) (hg : ContDiffOn ℝ 1 g U) (w : E d) :
    ∫ t, f t * fderiv ℝ g t w = -∫ t, fderiv ℝ f t w * g t := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hdf : Continuous (fun t => fderiv ℝ f t w) :=
    (hf1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdfc : HasCompactSupport (fun t => fderiv ℝ f t w) := hfc.fderiv_apply (𝕜 := ℝ) w
  have hdfU : tsupport (fun t => fderiv ℝ f t w) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ w).trans hfU
  have hgc : ContinuousOn g U := hg.continuousOn
  have hdgc : ContinuousOn (fun t => fderiv ℝ g t w) U :=
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (section3MC_integrable_mul_of_tsupport hU hdf hdfc hdfU hgc)
    (section3MC_integrable_mul_of_tsupport hU hf1.continuous hfc hfU hdgc)
    (section3MC_integrable_mul_of_tsupport hU hf1.continuous hfc hfU hgc)
    (fun x _ => hf1.differentiable one_ne_zero x) ?_
  intro x hx
  exact (hg.differentiableOn one_ne_zero x (hfU hx)).differentiableAt (hU.mem_nhds (hfU hx))

/-- A fixed smooth bump on `E d` with first and second derivative bounds. -/
theorem section3MC_exists_bump (d : ℕ) :
    ∃ (φ₀ : E d → ℝ) (M₁ M₂ : ℝ), ContDiff ℝ ∞ φ₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ t, 0 ≤ φ₀ t ∧ φ₀ t ≤ 1) ∧ (∀ t, ‖t‖ ≤ 1 / 4 → φ₀ t = 1) ∧
      tsupport φ₀ ⊆ Metric.closedBall 0 (1 / 2) ∧
      (∀ t, ‖fderiv ℝ φ₀ t‖ ≤ M₁) ∧ (∀ t, ‖fderiv ℝ (fderiv ℝ φ₀) t‖ ≤ M₂) := by
  let b : ContDiffBump (0 : E d) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hφ : ContDiff ℝ ∞ (fun t => b t) := b.contDiff
  have hcs : HasCompactSupport (fun t => b t) := b.hasCompactSupport
  obtain ⟨C, hC0, hC⟩ := hcs.exists_bound_iteratedFDeriv hφ 2
  refine ⟨fun t => b t, C, C, hφ, hC0, hC0, fun t => ⟨b.nonneg, b.le_one⟩, ?_, ?_,
    fun t => ?_, fun t => ?_⟩
  · intro t ht
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ht
  · intro x hx
    have hx' : x ∈ tsupport b := hx
    rw [b.tsupport_eq] at hx'
    exact hx'
  · rw [← norm_iteratedFDeriv_one]
    exact hC 1 (by norm_num) t
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hC 2 (by norm_num) t

theorem section3MC_scaled_bump {d : ℕ} {φ₀ : E d → ℝ} {M₁ M₂ : ℝ} (hφ₀ : ContDiff ℝ ∞ φ₀)
    (hM₁ : ∀ t, ‖fderiv ℝ φ₀ t‖ ≤ M₁) (hM₂ : ∀ t, ‖fderiv ℝ (fderiv ℝ φ₀) t‖ ≤ M₂)
    (ξ : E d) {r : ℝ} (hr : 0 < r) (w : E d) :
    (∀ t, fderiv ℝ (fun t => φ₀ (r⁻¹ • (t - ξ))) t w = r⁻¹ * fderiv ℝ φ₀ (r⁻¹ • (t - ξ)) w) ∧
    (∀ t, |fderiv ℝ (fun t => φ₀ (r⁻¹ • (t - ξ))) t w| ≤ M₁ / r * ‖w‖) ∧
    (∀ t, |fderiv ℝ (fun t => fderiv ℝ (fun t => φ₀ (r⁻¹ • (t - ξ))) t w) t w| ≤
      M₂ / r ^ 2 * ‖w‖ ^ 2) := by
  have hA (t : E d) : HasFDerivAt (fun t : E d => r⁻¹ • (t - ξ))
      (r⁻¹ • ContinuousLinearMap.id ℝ (E d)) t := by
    exact ((hasFDerivAt_id t).sub_const ξ).const_smul r⁻¹
  have hd₀ : Differentiable ℝ φ₀ := hφ₀.differentiable (by simp)
  have hd₁ : Differentiable ℝ (fderiv ℝ φ₀) :=
    (hφ₀.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hfirst (t : E d) :
      fderiv ℝ (fun t => φ₀ (r⁻¹ • (t - ξ))) t w = r⁻¹ * fderiv ℝ φ₀ (r⁻¹ • (t - ξ)) w := by
    have h := ((hd₀ _).hasFDerivAt.comp t (hA t)).fderiv
    rw [show (fun t => φ₀ (r⁻¹ • (t - ξ))) = φ₀ ∘ (fun t : E d => r⁻¹ • (t - ξ)) from rfl, h]
    simp [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]
  refine ⟨hfirst, ?_, ?_⟩
  · intro t
    rw [hfirst, abs_mul, abs_of_pos (inv_pos.mpr hr)]
    calc r⁻¹ * |fderiv ℝ φ₀ (r⁻¹ • (t - ξ)) w| ≤ r⁻¹ * (M₁ * ‖w‖) := by
          gcongr
          exact (Real.norm_eq_abs _ ▸ (fderiv ℝ φ₀ _).le_opNorm w).trans
            (mul_le_mul_of_nonneg_right (hM₁ _) (norm_nonneg w))
      _ = M₁ / r * ‖w‖ := by field_simp
  · intro t
    have hfun : (fun t => fderiv ℝ (fun t => φ₀ (r⁻¹ • (t - ξ))) t w) =
        fun t => r⁻¹ * fderiv ℝ φ₀ (r⁻¹ • (t - ξ)) w := funext hfirst
    rw [hfun]
    have hc : HasFDerivAt (fun z => fderiv ℝ φ₀ z w)
        ((fderiv ℝ (fderiv ℝ φ₀) (r⁻¹ • (t - ξ))).flip w) (r⁻¹ • (t - ξ)) := by
      have := (hd₁ (r⁻¹ • (t - ξ))).hasFDerivAt.clm_apply (hasFDerivAt_const w (r⁻¹ • (t - ξ)))
      simpa using this
    have hcomp := ((hc.comp t (hA t)).const_mul r⁻¹).fderiv
    rw [show (fun t => r⁻¹ * fderiv ℝ φ₀ (r⁻¹ • (t - ξ)) w) =
      (fun t => r⁻¹ * ((fun z => fderiv ℝ φ₀ z w) ∘ (fun t : E d => r⁻¹ • (t - ξ))) t) from rfl,
      hcomp]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul, map_smul, ContinuousLinearMap.id_apply]
    have hb : |fderiv ℝ (fderiv ℝ φ₀) (r⁻¹ • (t - ξ)) w w| ≤ M₂ * ‖w‖ ^ 2 := by
      have h1 := (fderiv ℝ (fderiv ℝ φ₀) (r⁻¹ • (t - ξ))).le_opNorm w
      have h2 := (fderiv ℝ (fderiv ℝ φ₀) (r⁻¹ • (t - ξ)) w).le_opNorm w
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ (fderiv ℝ φ₀) (r⁻¹ • (t - ξ)) w w‖ ≤
            ‖fderiv ℝ (fderiv ℝ φ₀) (r⁻¹ • (t - ξ)) w‖ * ‖w‖ := h2
        _ ≤ (‖fderiv ℝ (fderiv ℝ φ₀) (r⁻¹ • (t - ξ))‖ * ‖w‖) * ‖w‖ := by gcongr
        _ ≤ (M₂ * ‖w‖) * ‖w‖ := by gcongr; exact hM₂ _
        _ = M₂ * ‖w‖ ^ 2 := by ring
    have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
    rw [abs_mul, abs_mul, abs_of_pos hrinv]
    calc r⁻¹ * (r⁻¹ * |fderiv ℝ (fderiv ℝ φ₀) (r⁻¹ • (t - ξ)) w w|) ≤
        r⁻¹ * (r⁻¹ * (M₂ * ‖w‖ ^ 2)) := by gcongr
      _ = M₂ / r ^ 2 * ‖w‖ ^ 2 := by field_simp

/-- Facts about the scaled bump at a legal centre. -/
theorem section3MC_bump_facts {d : ℕ} {φ₀ : E d → ℝ} (hφ₀ : ContDiff ℝ ∞ φ₀)
    (hφ₀01 : ∀ t, 0 ≤ φ₀ t ∧ φ₀ t ≤ 1) (hφ₀one : ∀ t, ‖t‖ ≤ 1 / 4 → φ₀ t = 1)
    (hφ₀s : tsupport φ₀ ⊆ Metric.closedBall 0 (1 / 2)) (ξ : E d) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (fun t => φ₀ (r⁻¹ • (t - ξ))) ∧
    HasCompactSupport (fun t => φ₀ (r⁻¹ • (t - ξ))) ∧
    tsupport (fun t => φ₀ (r⁻¹ • (t - ξ))) ⊆ Metric.closedBall ξ (r / 2) ∧
    (∀ t, 0 ≤ φ₀ (r⁻¹ • (t - ξ)) ∧ φ₀ (r⁻¹ • (t - ξ)) ≤ 1) ∧
    (∀ t ∈ Metric.closedBall ξ (r / 4), φ₀ (r⁻¹ • (t - ξ)) = 1) := by
  have hA : ContDiff ℝ ∞ (fun t : E d => r⁻¹ • (t - ξ)) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have hsupp : tsupport (fun t => φ₀ (r⁻¹ • (t - ξ))) ⊆ Metric.closedBall ξ (r / 2) := by
    refine closure_minimal (fun t ht => ?_) Metric.isClosed_closedBall
    have h1 : r⁻¹ • (t - ξ) ∈ Metric.closedBall (0 : E d) (1 / 2) :=
      hφ₀s (subset_tsupport _ ht)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)] at h1
    rw [Metric.mem_closedBall, dist_eq_norm]
    have := (inv_mul_le_iff₀ hr).mp h1
    linarith
  refine ⟨hφ₀.comp hA, ?_, hsupp, fun t => hφ₀01 _, fun t ht => hφ₀one _ ?_⟩
  · exact IsCompact.of_isClosed_subset (isCompact_closedBall ξ (r / 2)) (isClosed_tsupport _)
      hsupp
  · rw [Metric.mem_closedBall, dist_eq_norm] at ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    rw [inv_mul_le_iff₀ hr]
    linarith

end PaperFormalization.Internal
