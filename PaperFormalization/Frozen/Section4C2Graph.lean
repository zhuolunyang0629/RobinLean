module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Twice continuously differentiable graph data -/

set_option autoImplicit false

@[expose] public section

open scoped ContDiff

namespace PaperFormalization.Section4

def section4C2Graph (d : ℕ) (R : ℝ) :=
  {h : EuclideanSpace ℝ (Fin d) → ℝ //
    ContDiffOn ℝ 2 h (Metric.ball 0 R)}

end PaperFormalization.Section4

end
