module

public import PaperFormalization.Internal.Section8StepWGStatements
public import PaperFormalization.Internal.GT836TraceChartPullback
public import PaperFormalization.Internal.Section5UHReducedEquation
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FunProp

/-! # STEPW-G (Section 8): the linear corrector (sub-contract S1)

`ℓ(t) = ⟨p, t⟩` is realised in `H¹(ball 0 r)` through a bump cut-off equal to `1` on the ball
(`GT836TraceChart.exists_h1_of_contDiff`), with gradient `p`. The weak equation
`∫ ∇ψ · (ε + |t|²) p + ∫ (2γ⁻¹ ⟨p,t⟩ + (2 − 2γ⁻¹) ⟨p,t⟩) ψ = 0` is the integration by parts
`∫ (ε + |t|²) ∂_p ψ = −∫ 2 ⟨p, t⟩ ψ` (`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology ContDiff

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section5

/-- Integration by parts against the weight `ε + |t|²` in the direction `p`. -/
theorem section8_stepwg_ibp {d : ℕ} (ε : ℝ) (p : EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ t, (ε + ‖t‖ ^ 2) * fderiv ℝ ψ t p = -∫ t, 2 * inner ℝ p t * ψ t := by
  have hf : ∀ x : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun t : EuclideanSpace ℝ (Fin d) => ε + ‖t‖ ^ 2) (2 • innerSL ℝ x) x :=
    fun x => ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_add ε
  have hfd : ∀ x : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun t : EuclideanSpace ℝ (Fin d) => ε + ‖t‖ ^ 2) x p = 2 * inner ℝ p x := by
    intro x
    rw [(hf x).fderiv]
    simp only [_root_.smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
    rw [real_inner_comm]
  have hψd : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hDcs : HasCompactSupport (fun t => fderiv ℝ ψ t p) :=
    (hc.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => L p) (by simp)
  have hcf : Continuous (fun t : EuclideanSpace ℝ (Fin d) => ε + ‖t‖ ^ 2) := by fun_prop
  have hcin : Continuous (fun t : EuclideanSpace ℝ (Fin d) => 2 * inner ℝ p t) :=
    continuous_const.mul (continuous_const.inner continuous_id)
  have e1 : (fun x => fderiv ℝ (fun t : EuclideanSpace ℝ (Fin d) => ε + ‖t‖ ^ 2) x p * ψ x) =
      fun x => 2 * inner ℝ p x * ψ x := funext fun x => by rw [hfd x]
  have j1 : Integrable (fun x => fderiv ℝ (fun t : EuclideanSpace ℝ (Fin d) => ε + ‖t‖ ^ 2) x p *
      ψ x) := by
    rw [e1]
    exact (hcin.mul hψ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := fun t => 2 * inner ℝ p t) hc)
  have j2 : Integrable (fun x => (ε + ‖x‖ ^ 2) * fderiv ℝ ψ x p) :=
    (hcf.mul (hψd.clm_apply continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := fun t : EuclideanSpace ℝ (Fin d) => ε + ‖t‖ ^ 2) hDcs)
  have j3 : Integrable (fun x => (ε + ‖x‖ ^ 2) * ψ x) :=
    (hcf.mul hψ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := fun t : EuclideanSpace ℝ (Fin d) => ε + ‖t‖ ^ 2) hc)
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun t : EuclideanSpace ℝ (Fin d) => ε + ‖t‖ ^ 2) (g := ψ) (v := p) j1 j2 j3
    (fun x _ => (hf x).differentiableAt) (fun x _ => hψ1 x)
  rw [key, e1]

/-- S1: the linear corrector is a reduced solution. -/
theorem section8_stepwg_linear_corrector : section8_stepwg_linear_corrector_statement := by
  intro d r ε γ hε hγ p hr
  let ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) p
  have hℓ : ∀ y, ℓ y = inner ℝ p y := fun y => InnerProductSpace.toDual_apply_apply
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨r, 2 * r, hr, by linarith⟩
  have hφ1 : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, φ t = 1 := fun t ht =>
    φ.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun t => φ t * ℓ t
  have hg : ContDiff ℝ 1 g := φ.contDiff.mul ℓ.contDiff
  have hgc : HasCompactSupport g := HasCompactSupport.mul_right (f' := fun t => ℓ t) φ.hasCompactSupport
  obtain ⟨L, hL1, hL2⟩ := GT836TraceChart.exists_h1_of_contDiff
    (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) hg hgc
  have hgradp : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, gradient g t = p := by
    intro t ht
    have hloc : g =ᶠ[𝓝 t] ⇑ℓ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with y hy
      simp only [g, hφ1 y hy, one_mul]
    unfold gradient
    rw [hloc.fderiv_eq (𝕜 := ℝ), ℓ.fderiv]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm_apply_apply p
  have hLfst : (L.val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Metric.ball 0 r)]
      (fun t => inner ℝ p t) := by
    filter_upwards [hL1, ae_restrict_mem measurableSet_ball] with t h1 h2
    rw [h1]
    simp only [g, hφ1 t h2, one_mul, hℓ]
  have hLsnd : (L.val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Metric.ball 0 r)] (fun _ => p) := by
    filter_upwards [hL2, ae_restrict_mem measurableSet_ball] with t h1 h2
    rw [h1, hgradp t h2]
  refine ⟨L, hLfst, locallyIntegrableOn_zero, ?_, ?_⟩
  · exact (Continuous.locallyIntegrable (continuous_const.mul
      (continuous_const.inner continuous_id))).locallyIntegrableOn _
  intro ψ hψ hcomp hsupp
  have hψd : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  have hDcs : HasCompactSupport (fun t => fderiv ℝ ψ t p) :=
    (hcomp.fderiv ℝ).comp_left (g := fun Lm : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => Lm p) (by simp)
  have hcin : Continuous (fun t : EuclideanSpace ℝ (Fin d) => inner ℝ p t) :=
    continuous_const.inner continuous_id
  have i1 : Integrable (fun t => (ε + ‖t‖ ^ 2) * fderiv ℝ ψ t p) :=
    ((by fun_prop : Continuous fun t : EuclideanSpace ℝ (Fin d) => ε + ‖t‖ ^ 2).mul
      (hψd.clm_apply continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := fun t : EuclideanSpace ℝ (Fin d) => ε + ‖t‖ ^ 2) hDcs)
  have i2 : ∀ c : ℝ, Integrable (fun t => (c * inner ℝ p t) * ψ t) := fun c =>
    ((continuous_const.mul hcin).mul hψ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := fun t => c * inner ℝ p t) hcomp)
  have e1 : (fun t => (fderiv ℝ ψ t) ((ε + 1 * ‖t‖ ^ 2) • L.val.snd t))
      =ᵐ[volume.restrict (Metric.ball 0 r)] fun t => (ε + ‖t‖ ^ 2) * fderiv ℝ ψ t p := by
    filter_upwards [hLsnd] with t ht
    rw [ht, map_smul, smul_eq_mul, one_mul]
  have e2 : (fun t => (2 * γ⁻¹ * L.val.fst t) * ψ t)
      =ᵐ[volume.restrict (Metric.ball 0 r)] fun t => (2 * γ⁻¹ * inner ℝ p t) * ψ t := by
    filter_upwards [hLfst] with t ht
    rw [ht]
  refine ⟨i1.restrict.congr e1.symm, by simp, (i2 _).restrict.congr e2.symm, (i2 _).restrict, ?_⟩
  have hout : ∀ t, t ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r → t ∉ tsupport ψ :=
    fun t ht h => ht (hsupp h)
  have I1 : ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      (fderiv ℝ ψ t) ((ε + 1 * ‖t‖ ^ 2) • L.val.snd t - (fun _ => 0) t) =
      ∫ t, (ε + ‖t‖ ^ 2) * fderiv ℝ ψ t p := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball 0 r)
      (f := fun t => (ε + ‖t‖ ^ 2) * fderiv ℝ ψ t p) (fun t ht => by
        simp [section5_rd_fderiv_eq_zero_of_notMem ψ (hout t ht)])]
    refine integral_congr_ae ?_
    filter_upwards [e1] with t ht
    simpa using ht
  have I2 : ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      (2 * γ⁻¹ * L.val.fst t + (2 - 2 * γ⁻¹) * inner ℝ p t) * ψ t =
      ∫ t, 2 * inner ℝ p t * ψ t := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball 0 r)
      (f := fun t => 2 * inner ℝ p t * ψ t) (fun t ht => by
        simp [image_eq_zero_of_notMem_tsupport (hout t ht)])]
    refine integral_congr_ae ?_
    filter_upwards [hLfst] with t ht
    rw [ht]; ring
  change (∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      (fderiv ℝ ψ t) ((ε + 1 * ‖t‖ ^ 2) • L.val.snd t - (fun _ => 0) t)) +
    (∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      (2 * γ⁻¹ * L.val.fst t + (2 - 2 * γ⁻¹) * inner ℝ p t) * ψ t) = 0
  rw [I1, I2, section8_stepwg_ibp ε p ψ hψ hcomp]
  ring

end PaperFormalization.Internal

end
