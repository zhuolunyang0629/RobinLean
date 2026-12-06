module

public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Internal.EvansNonvacuityGeometry
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! The literal unit-disk witness for the Evans–Morrey estimate. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem evans_unit_disk_zero_weak_gradient :
    PaperFormalization.Sobolev.has_weak_gradient_on
      ⟨Metric.ball (0 : dongli_E 2) 1, Metric.isOpen_ball⟩
      (fun _ => 0) (fun _ => 0) := by
  refine ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, ?_⟩
  intro v φ
  simp

theorem evans_e2_nonvacuity :
  let E := fun n : ℕ => EuclideanSpace ℝ (Fin n)
  let W : TopologicalSpace.Opens (E 2) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  (0 < (2 : ℕ)) ∧ (((2 : ℕ) : ℝ≥0∞) < (4 : ℝ≥0∞)) ∧
  Bornology.IsBounded (W : Set (E 2)) ∧ PaperFormalization.Geometry.evans_c1_boundary W ∧
  PaperFormalization.Sobolev.has_weak_gradient_on W (fun _ => 0) (fun _ => 0) ∧
  MemLp (fun _ : E 2 => (0 : ℝ)) 4 (volume.restrict (W : Set (E 2))) ∧
  MemLp (fun _ : E 2 => (0 : E 2)) 4 (volume.restrict (W : Set (E 2))) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, Metric.isBounded_ball,
    evans_unit_disk_c1_boundary, evans_unit_disk_zero_weak_gradient,
    MemLp.zero, MemLp.zero⟩

end PaperFormalization.Internal

end
