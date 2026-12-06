module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Essential weighted supremum

The weighted norm (5.3).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Section5

noncomputable def section5WeightedNorm {d : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] (ε : ℝ) (_hε : 0 < ε) (σ s : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → E) : ℝ≥0∞ :=
  eLpNorm (fun t => ‖F t‖ / (‖t‖ ^ σ * (ε + ‖t‖ ^ 2) ^ (1 - s)))
    ∞ (volume.restrict (S \ {0}))

end PaperFormalization.Section5

end
