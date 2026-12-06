module

public import PaperFormalization.Internal.Section5HomogeneousRepLowDimInterval
import PaperFormalization.Internal.WeakGradientZeroConstant
import PaperFormalization.Internal.WeakGradientLinear
import PaperFormalization.Internal.WeakGradientBasic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-! # A continuous weak gradient gives the classical derivative in the Euclidean chart. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace PaperFormalization.Internal

theorem section5_a01_derivative_of_continuous_weak_gradient {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hf : ContinuousOn f (Metric.ball 0 R)) (hg : Continuous g)
    (hw : Sobolev.has_weak_gradient_on ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ f g)
    (t : ℝ) (ht : section5_a01_line t ∈ Metric.ball 0 R) :
    HasDerivAt (fun s => f (section5_a01_line s))
      (section5_a01_line.symm (g (section5_a01_line t))) t := by
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) :=
    ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let j := section5_a01_line
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) := ⟨R, R + 1, hR, lt_add_one R⟩
  let gcut : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x => χ x • g x
  have hgc : Continuous gcut := χ.continuous.smul hg
  have hgci : Integrable gcut := hgc.integrable_of_hasCompactSupport χ.hasCompactSupport.smul_right
  have hgceq (x : EuclideanSpace ℝ (Fin 1)) (hx : x ∈ Metric.ball 0 R) : gcut x = g x := by
    change χ x • g x = g x
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_smul]
  let P : EuclideanSpace ℝ (Fin 1) → ℝ := fun x =>
    ∫ s in (0 : ℝ)..j.symm x, j.symm (gcut (j s))
  have hPc : Continuous P := section5_a01_continuous_primitive hgci
  have hPw : Sobolev.has_weak_gradient_on B P gcut := section5_a01_weak_gradient_primitive B hgci
  have hgw : Sobolev.has_weak_gradient_on B P g := by
    apply (has_weak_gradient_on_congr_ae Filter.EventuallyEq.rfl ?_).mp hPw
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hgceq x hx
  have hzero : Sobolev.has_weak_gradient_on B (fun x => f x - P x) (fun _ => 0) := by
    simpa only [neg_one_mul, neg_one_smul, add_neg_cancel, sub_eq_add_neg] using
      has_weak_gradient_on_add hw (has_weak_gradient_on_smul (-1) hgw)
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_has_weak_gradient_on_zero (Metric.isConnected_ball hR) hzero
  have hae : f =ᵐ[volume.restrict (Metric.ball 0 R)] fun x => P x + c := by
    filter_upwards [hc] with x hx
    change f x - P x = c at hx
    linarith only [hx]
  have heq := (volume : Measure (EuclideanSpace ℝ (Fin 1))).eqOn_open_of_ae_eq hae
    Metric.isOpen_ball hf (hPc.add continuous_const).continuousOn
  have hq : Continuous (fun s => j.symm (gcut (j s))) :=
    j.symm.continuous.comp (hgc.comp j.continuous)
  have hd : HasDerivAt (fun s => P (j s) + c) (j.symm (gcut (j t))) t := by
    simpa only [P, j.symm_apply_apply] using
      (hq.integral_hasStrictDerivAt 0 t).hasDerivAt.add_const c
  rw [hgceq (j t) ht] at hd
  apply hd.congr_of_eventuallyEq
  have hnear : ∀ᶠ s in 𝓝 t, j s ∈ Metric.ball 0 R :=
    j.continuous.continuousAt.eventually (Metric.isOpen_ball.mem_nhds ht)
  filter_upwards [hnear] with s hs
  exact heq hs


end PaperFormalization.Internal
