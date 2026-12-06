module

public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Zero-boundary Sobolev space

Used in Lemma 5.3.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Section5

def section5_mem_h10 {d : ℕ}
    (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (u : ↥(Sobolev.h1_subspace B)) : Prop :=
  u ∈ closure {w : ↥(Sobolev.h1_subspace B) |
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ (B : Set (EuclideanSpace ℝ (Fin d))) ∧
      f =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))] w.val.fst}

end PaperFormalization.Section5

end
