module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Order.LeftRightNhds
public import PaperFormalization.Frozen.Section5WeightedNorm
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Internal.Section6ReducedDecayClosed

/-!
# Proposition 6.2 with a nonresonance gap: proof provider (input-free)

Proof of the frozen theorem `PaperFormalization.Section6.section6_reduced_decay_2d_gap_controlled` by the internal theorem
`Internal.section6_reduced_decay_2d_gap_controlled`, whose type
`Internal.section6_reduced_decay_2d_gap_controlled_statement` has a body byte-identical to the frozen statement. No External module is imported.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization
open PaperFormalization.Section5

namespace PaperFormalization.Providers

theorem section6_reduced_decay_2d_gap_controlled_result :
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
        ENNReal.ofReal (R ^ min a p * Real.log (R₀ / R))) :=
  Internal.section6_reduced_decay_2d_gap_controlled

end PaperFormalization.Providers

end
