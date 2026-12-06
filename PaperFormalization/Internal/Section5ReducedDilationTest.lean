module

public import PaperFormalization.Internal.Section5ReducedDilationMeasure
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.Algebra.Support

/-! # Test functions and local integrability under the dilation

A test function `ψ` on `B_1` is `ψ_R(R ·)` for the test function `ψ_R = ψ(R⁻¹ ·)` on `B_R`, with
`Dψ(y) w = Dψ_R(R y)(R w)`. Local integrability on `B_R` transfers to the dilated function on
`B_1` through compact subsets.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))

/-- Local integrability on `B_R` transfers to the dilated function on `B_1`. -/
theorem section5_dilation_locallyIntegrableOn (d : ℕ) (R : ℝ) (hR : 0 < R)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : ℝ) {f : E d → V}
    (hf : LocallyIntegrableOn f (Metric.ball (0 : E d) R) volume) :
    LocallyIntegrableOn (fun t => a • f (R • t)) (Metric.ball (0 : E d) 1) volume := by
  rw [locallyIntegrableOn_iff Metric.isOpen_ball.isLocallyClosed] at hf ⊢
  intro K hK hKc
  have hpre := section5_dilation_preimage_ball d R hR
  have hinj : Function.Injective (fun t : E d => R • t) := smul_right_injective _ hR.ne'
  have hKT : (fun t : E d => R • t) ⁻¹' ((fun t : E d => R • t) '' K) = K :=
    Set.preimage_image_eq K hinj
  have hT : (fun t : E d => R • t) '' K ⊆ Metric.ball 0 R := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ (fun t : E d => R • t) ⁻¹' Metric.ball 0 R := by rw [hpre]; exact hK hy
    exact hy'
  have h := section5_dilation_integrable d R hR _
    (hf _ hT (hKc.image (continuous_const_smul R)))
  rw [hKT] at h
  exact h.smul a

/-- Pullback of a test function on `B_1` to `B_R`. -/
theorem section5_dilation_test (d : ℕ) (R : ℝ) (hR : 0 < R) (ψ : E d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Metric.ball (0 : E d) 1) :
    ContDiff ℝ ∞ (fun x : E d => ψ (R⁻¹ • x)) ∧
    HasCompactSupport (fun x : E d => ψ (R⁻¹ • x)) ∧
    tsupport (fun x : E d => ψ (R⁻¹ • x)) ⊆ Metric.ball (0 : E d) R := by
  refine ⟨hψ.comp (contDiff_id.const_smul R⁻¹), ?_, ?_⟩
  · exact hψc.comp_homeomorph
      (Homeomorph.smul (isUnit_iff_ne_zero.2 (inv_ne_zero hR.ne')).unit)
  · refine (tsupport_comp_subset_preimage ψ (continuous_const_smul R⁻¹)).trans ?_
    intro x hx
    have h1 : R⁻¹ • x ∈ Metric.ball (0 : E d) 1 := hψs hx
    rw [← section5_dilation_preimage_ball d R hR] at h1
    simpa only [Set.mem_preimage, smul_inv_smul₀ hR.ne'] using h1

/-- Chain rule for `ψ = ψ(R⁻¹ ·) ∘ (R ·)`. -/
theorem section5_dilation_fderiv_apply (d : ℕ) (R : ℝ) (hR : 0 < R) (ψ : E d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (y w : E d) :
    fderiv ℝ ψ y w = fderiv ℝ (fun x : E d => ψ (R⁻¹ • x)) (R • y) (R • w) := by
  have hd : DifferentiableAt ℝ (fun x : E d => ψ (R⁻¹ • x)) (R • y) :=
    ((hψ.comp (contDiff_id.const_smul R⁻¹)).differentiable (by simp)) _
  have hX : HasFDerivAt (fun t : E d => R • t) (R • ContinuousLinearMap.id ℝ (E d)) y :=
    (hasFDerivAt_id y).const_smul R
  have hc := hd.hasFDerivAt.comp y hX
  have hfun : ((fun x : E d => ψ (R⁻¹ • x)) ∘ fun t : E d => R • t) = ψ := by
    funext x
    simp only [Function.comp_apply, inv_smul_smul₀ hR.ne']
  rw [hfun] at hc
  rw [hc.fderiv]
  simp

end PaperFormalization.Internal

end
