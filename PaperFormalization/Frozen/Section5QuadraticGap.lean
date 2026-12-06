module

public import PaperFormalization.Frozen.Section4C2Graph
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Quadratic gap remainders

The remainder hypotheses (1.8)–(1.9), used by Theorems 1.1, 1.4, 1.5, 8.1, 8.2 and Lemmas 5.5–5.6.
-/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Section5

def section5_quadratic_gap {d : ℕ} {R : ℝ} (_hR : 0 < R)
    (μ : ℝ) (_hμ : 0 < μ) (σ : ℝ≥0) (_hσ : 0 < σ) (_hσ_lt : σ < 1) (h : Fin 2 → Section4.section4C2Graph d R) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
    |(h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2| ≤ A * ‖t‖ ^ (2 + (σ : ℝ)) ∧
    ‖gradient (h 0).val t - gradient (h 1).val t - (2 * μ) • t‖ ≤
      A * ‖t‖ ^ (1 + (σ : ℝ))

end PaperFormalization.Section5

end
