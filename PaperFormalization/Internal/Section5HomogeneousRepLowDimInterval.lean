module

public import PaperFormalization.Internal.Section5HomogeneousRepLowDimPrimitive
public import PaperFormalization.Frozen.H1Subspace
import PaperFormalization.Internal.Section5ReducedIdentityIntegrability
import PaperFormalization.Internal.WeakGradientZeroConstant
import PaperFormalization.Internal.WeakGradientLinear
import PaperFormalization.Internal.WeakGradientBasic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith

/-! # Continuous representatives for the frozen H¹ carrier on one-dimensional balls. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace PaperFormalization.Internal

theorem section5_a01_continuous_of_weak_gradient_ball {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hw : Sobolev.has_weak_gradient_on ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ f g)
    (hg : IntegrableOn g (Metric.ball 0 R)) :
    ∃ v : EuclideanSpace ℝ (Fin 1) → ℝ, Continuous v ∧
      v =ᵐ[volume.restrict (Metric.ball 0 R)] f := by
  classical
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) :=
    ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let gext : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    (B : Set (EuclideanSpace ℝ (Fin 1))).indicator g
  have hgext : Integrable gext := hg.integrable_indicator B.isOpen.measurableSet
  let P : EuclideanSpace ℝ (Fin 1) → ℝ := fun x =>
    ∫ t in (0 : ℝ)..section5_a01_line.symm x,
      section5_a01_line.symm (gext (section5_a01_line t))
  have hPc : Continuous P := section5_a01_continuous_primitive hgext
  have hPg : Sobolev.has_weak_gradient_on B P gext := section5_a01_weak_gradient_primitive B hgext
  have hgg : gext =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin 1)))] g := by
    filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with x hx
    exact Set.indicator_of_mem hx _
  have hPg' : Sobolev.has_weak_gradient_on B P g :=
    (has_weak_gradient_on_congr_ae Filter.EventuallyEq.rfl hgg).mp hPg
  have hzero : Sobolev.has_weak_gradient_on B (fun x => f x - P x) (fun _ => 0) := by
    simpa only [neg_one_mul, neg_one_smul, add_neg_cancel, sub_eq_add_neg] using
      has_weak_gradient_on_add hw (has_weak_gradient_on_smul (-1) hPg')
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_has_weak_gradient_on_zero (Metric.isConnected_ball hR) hzero
  refine ⟨fun x => P x + c, hPc.add continuous_const, ?_⟩
  filter_upwards [hc] with x hx
  change f x - P x = c at hx
  linarith only [hx]

theorem section5_a01_interval_continuous_representative : ∀ (R : ℝ),
    let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) :=
      ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    ∀ u : ↥(Sobolev.h1_subspace B),
    ∃ v : EuclideanSpace ℝ (Fin 1) → ℝ, ContinuousOn v (Metric.ball 0 R) ∧
      v =ᵐ[volume.restrict (Metric.ball 0 R)] u.val.fst := by
  intro R B u
  by_cases hR : 0 < R
  · obtain ⟨v, hv, heq⟩ := section5_a01_continuous_of_weak_gradient_ball hR u.property
      (section5_integrable_of_memLp_ball (Lp.memLp u.val.snd))
    exact ⟨v, hv.continuousOn, heq⟩
  · refine ⟨fun _ => 0, continuousOn_const, ?_⟩
    simp only [Metric.ball_eq_empty.mpr (le_of_not_gt hR), Measure.restrict_empty,
      MeasureTheory.ae_zero]
    exact Filter.eventually_bot



end PaperFormalization.Internal
