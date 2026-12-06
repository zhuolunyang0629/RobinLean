module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # Integrability of the tested terms in the reduced weak identity

Each clause is proved from L² information on a ball and the smooth compactly supported test
function; nothing is read off a total Bochner integral. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ContDiff

namespace PaperFormalization.Internal

/-- L² classes on a ball are integrable there. -/
theorem section5_integrable_of_memLp_ball {d : ℕ} {R : ℝ} {β : Type*} [NormedAddCommGroup β]
    {f : EuclideanSpace ℝ (Fin d) → β}
    (hf : MemLp f 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))) :
    Integrable f (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
  have : IsFiniteMeasure
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact hf.integrable one_le_two

/-- Derivative of a test function against a bounded-coefficient L² vector field. -/
theorem section5_integrable_fderiv_apply_smul {d : ℕ} {R : ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {a : EuclideanSpace ℝ (Fin d) → ℝ} (ha : Continuous a) {Ca : ℝ}
    (hCa : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, |a t| ≤ Ca)
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hw : MemLp w 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))) :
    Integrable (fun t => (fderiv ℝ ψ t) (a t • w t))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
  have hcont : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support (hc.fderiv ℝ)
  have hint : Integrable (fun t => C * (Ca * ‖w t‖))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    ((section5_integrable_of_memLp_ball hw).norm.const_mul Ca).const_mul C
  refine hint.mono' ?_ ?_
  · exact ContinuousLinearMap.aestronglyMeasurable_comp₂
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) hcont.aestronglyMeasurable
      (ha.aestronglyMeasurable.smul hw.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet)] with t ht
    calc ‖(fderiv ℝ ψ t) (a t • w t)‖ ≤ ‖fderiv ℝ ψ t‖ * ‖a t • w t‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * (Ca * ‖w t‖) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hC t) (mul_le_mul_of_nonneg_right (hCa t ht) (norm_nonneg _))
            (by positivity) ((norm_nonneg _).trans (hC t))

/-- A scalar L² class against a bounded test function. -/
theorem section5_integrable_memLp_mul_test {d : ℕ} {R : ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))) :
    Integrable (fun t => f t * ψ t)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
  obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hc
  refine ((section5_integrable_of_memLp_ball hf).norm.mul_const C).mono'
    (hf.aestronglyMeasurable.mul hψ.continuous.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)

/-- A locally integrable function on the ball against a test function with compact support
inside the ball. -/
theorem section5_integrable_locallyIntegrableOn_mul_test {d : ℕ} {R : ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : LocallyIntegrableOn G (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) volume) :
    Integrable (fun t => G t * ψ t)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
  obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hc
  have hK : IntegrableOn G (tsupport ψ) volume := hG.integrableOn_compact_subset hsub hc
  have hKm : IntegrableOn (fun t => G t * ψ t) (tsupport ψ) volume :=
    hK.mul_bdd hψ.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have hall : Integrable (fun t => G t * ψ t) volume := by
    refine hKm.integrable_of_forall_notMem_eq_zero ?_
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  exact hall.restrict

end PaperFormalization.Internal

end
