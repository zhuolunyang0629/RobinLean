module

public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Source graph data with the ruled C¹,¹ bound -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Section3

def section3_graph_geometry {d : ℕ} (R c₁ c₂ : ℝ)
    (h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ i, h i 0 = 0 ∧ HasFDerivAt (h i) (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0 ∧
    ContDiffOn ℝ 1 (h i) (Metric.ball 0 R)) ∧
  (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
    c₁ * ‖y‖ ^ 2 ≤ h 0 y - h 1 y) ∧
  ∑ i : Fin 2, (section3SupNorm (Metric.ball 0 R) (h i) +
      section3SupNorm (Metric.ball 0 R) (fderiv ℝ (h i)) +
      section3HolderSeminorm 1 (Metric.ball 0 R) (fderiv ℝ (h i))) ≤ ENNReal.ofReal c₂

end PaperFormalization.Section3

end
