module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

private theorem section5_radial_norm_fderiv
    {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (hx : x ≠ 0) (w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖) x w =
      inner ℝ x w / ‖x‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hx2 : ‖x‖ ^ 2 ≠ 0 := by
    apply pow_ne_zero
    exact hxnorm
  have hsq : HasFDerivAt (fun y : E => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsqrt : HasFDerivAt Real.sqrt
      ((1 / (2 * ‖x‖)) • ContinuousLinearMap.id ℝ ℝ) (‖x‖ ^ 2) := by
    convert (Real.hasDerivAt_sqrt hx2).hasFDerivAt using 1
    ext z
    simp [ContinuousLinearMap.smul_apply, smul_eq_mul,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg x)]
  have hn : HasFDerivAt (fun y : E => ‖y‖)
      (((1 / (2 * ‖x‖)) • ContinuousLinearMap.id ℝ ℝ).comp (2 • innerSL ℝ x)) x := by
    have h := hsqrt.comp x hsq
    have heq : (fun y : E => Real.sqrt (‖y‖ ^ 2)) = fun y => ‖y‖ := by
      funext y
      simp [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg y)]
    exact h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq.symm)
  rw [hn.fderiv]
  simp [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hxnorm]

theorem section5_radial_test
    (d : ℕ) (R : ℝ) (η : ℝ → ℝ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Set.Ioo 0 R) :
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => η ‖x‖
    ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Metric.ball 0 R ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)), x ≠ 0 →
        ∀ w : EuclideanSpace ℝ (Fin d),
          fderiv ℝ ψ x w = deriv η ‖x‖ * (inner ℝ x w / ‖x‖) := by
  dsimp only
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => η ‖x‖
  have h0 : (0 : ℝ) ∉ tsupport η := by
    intro h
    exact (lt_irrefl (0 : ℝ)) ((hηs h).1)
  have hηzero : η =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    filter_upwards [(notMem_tsupport_iff_eventuallyEq).mp h0] with t ht
    exact ht
  have hnormtendsto : Tendsto (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖)
      (𝓝 (0 : EuclideanSpace ℝ (Fin d))) (𝓝 (0 : ℝ)) := by
    simpa using (continuous_norm.continuousAt (x := (0 : EuclideanSpace ℝ (Fin d)))).tendsto
  have hψzero : ψ =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin d))] fun _ => 0 := by
    filter_upwards [hηzero.comp_tendsto hnormtendsto] with x hx
    exact hx
  have hψcont : ContDiff ℝ ∞ ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      exact contDiffAt_const.congr_of_eventuallyEq hψzero
    · exact hη.contDiffAt.comp x (contDiffAt_norm ℝ hx)
  have hψsupport : Function.support ψ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    intro x hx
    have hηne : η ‖x‖ ≠ 0 := by
      intro hz
      exact hx (by simpa [ψ] using hz)
    have hts : ‖x‖ ∈ tsupport η := by
      change ‖x‖ ∈ closure (Function.support η)
      exact subset_closure (by simpa [Function.mem_support] using hηne)
    have hr : ‖x‖ < R := (hηs hts).2
    exact mem_closedBall_zero_iff.mpr hr.le
  have hψcs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hψsupport
  have hψts : tsupport ψ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    intro x hx
    have hnorm : ‖x‖ ∈ tsupport η :=
      tsupport_comp_subset_preimage (f := fun y : EuclideanSpace ℝ (Fin d) => ‖y‖)
        η continuous_norm hx
    exact mem_ball_zero_iff.mpr ((hηs hnorm).2)
  refine ⟨hψcont, hψcs, hψts, ?_⟩
  intro x hx w
  have hηderiv : HasDerivAt η (deriv η ‖x‖) ‖x‖ :=
    (hη.differentiable (by simp)).differentiableAt.hasDerivAt
  have hnormderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖)
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖) x) x :=
    (contDiffAt_norm ℝ hx).differentiableAt one_ne_zero |>.hasFDerivAt
  have hcomp := hηderiv.comp_hasFDerivAt x hnormderiv
  change fderiv ℝ (η ∘ (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖)) x w = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, section5_radial_norm_fderiv x hx w]

end PaperFormalization.Internal
