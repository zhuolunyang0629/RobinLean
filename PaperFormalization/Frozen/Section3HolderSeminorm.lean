module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HolderNorm

/-! # All-pairs Hölder seminorm -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal

namespace PaperFormalization.Section3

noncomputable def section3HolderSeminorm {d : ℕ} {F : Type*}
    [PseudoEMetricSpace F] (β : ℝ≥0)
    (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → F) : ℝ≥0∞ :=
  eHolderNorm β (fun x : S => f x)

end PaperFormalization.Section3

end
