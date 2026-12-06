module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5WeightedNorm
public import PaperFormalization.Frozen.Section5SphereProbability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.Order.LeftRightNhds

/-! # Section 6: statement of Proposition 6.2 (gap-controlled form)

Proposition definition only; nothing here asserts it.

* `section6_reduced_decay_2d_gap_controlled_statement`: Proposition 6.2 with the nonresonance gap `δ`
  chosen before `C`, the proof target.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Proposition 6.2, gap-controlled form (`section6_reduced_decay_2d_gap_controlled_statement`). -/
def section6_reduced_decay_2d_gap_controlled_statement : Prop :=
  ∀ (n : ℕ), n = 2 → ∀ (hd : 1 ≤ n - 1) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (σ s δ : ℝ), 0 < σ → 0 ≤ s → s ≤ 1 / 2 → 0 < δ →
  ∃ C : ℝ, 0 < C ∧ ∀ (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ),
  let α := (-((n : ℝ) - 1) +
    Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2
  let a := min α 1
  let p := 1 + σ - 2 * s
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩
  ∀ (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (G : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace B)),
    section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u F G →
    section5WeightedNorm ε hε σ s (Metric.ball 0 R₀) F < (∞ : ℝ≥0∞) →
    section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 R₀) G < (∞ : ℝ≥0∞) →
  ∃ v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
    ContinuousOn v (Metric.ball 0 R₀) ∧
    v =ᵐ[volume.restrict (Metric.ball 0 R₀)] u.val.fst ∧
    MemLp v 2 (section5SphereProbability (n - 1) hd R₀ hR₀) ∧
    Tendsto (fun r : ℝ => eLpNorm
      (fun θ : EuclideanSpace ℝ (Fin (n - 1)) => v (r • θ) - v (R₀ • θ)) 2
      (section5SphereProbability (n - 1) hd 1 zero_lt_one))
      (𝓝[<] R₀) (𝓝 0) ∧
    let M := section5WeightedNorm ε hε σ s (Metric.ball 0 R₀) F +
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 R₀) G
    let μ₀ := section5SphereProbability (n - 1) hd R₀ hR₀
    let A₀ := eLpNorm (fun t => v t - v 0) 2 μ₀
    ∀ (R : ℝ) (hR : 0 < R), R < R₀ / 2 →
      let μR := section5SphereProbability (n - 1) hd R hR
      let w₀ := eLpNorm (fun t => v t - v 0) 2 μR
      (p ≠ a → δ ≤ |p - a| → w₀ ≤ ENNReal.ofReal C * (M + A₀) * ENNReal.ofReal (R ^ min a p)) ∧
      (p = a → w₀ ≤ ENNReal.ofReal C * (M + A₀) *
        ENNReal.ofReal (R ^ min a p * Real.log (R₀ / R)))

end PaperFormalization.Internal

end
