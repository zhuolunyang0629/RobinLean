module

public import PaperFormalization.Frozen.Section5ReducedSolution
import PaperFormalization.Internal.WeakGradientBasic
import PaperFormalization.Internal.WeakGradientCompSmooth

/-! # Section 5 spherical mean representative gradient

A smooth representative of an H¹ function has the same weak and classical
gradient almost everywhere on the ball.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev
open scoped ContDiff Topology

namespace PaperFormalization.Internal

/-- Identify the gradient of a local smooth representative with the H¹
gradient almost everywhere on the ball. -/
theorem section5_representative_gradient
    (d : ℕ) (R : ℝ) :
    let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
      ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    ∀ (u : ↥(Sobolev.h1_subspace B)) (v : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiffOn ℝ 1 v (Metric.ball 0 R) →
      v =ᵐ[volume.restrict (Metric.ball 0 R)] u.val.fst →
      gradient v =ᵐ[volume.restrict (Metric.ball 0 R)] u.val.snd := by
  dsimp only
  intro u v hv hrep
  have hweak : Sobolev.has_weak_gradient_on
      ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ v u.val.snd :=
    (has_weak_gradient_on_congr_ae hrep.symm Filter.EventuallyEq.rfl).mp u.property
  have hclass : Sobolev.has_weak_gradient_on
      ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ v (gradient v) :=
    has_weak_gradient_on_gradient_of_contDiffOn _ hv
  exact (ae_eq_of_has_weak_gradient_on hweak hclass).symm

end PaperFormalization.Internal

end
