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
public import PaperFormalization.Internal.Section5ReducedDecayInterfaces
public import PaperFormalization.Internal.Section5ReducedDecayOfInputs
public import PaperFormalization.Internal.Section5HomogeneousDecayOfInputs
public import PaperFormalization.Internal.Section5ZeroModeOfGT811
public import PaperFormalization.Internal.Section5InhomogeneousRepOfGT822
public import PaperFormalization.Internal.Section5ZeroBoundaryScaled
import PaperFormalization.External.GT811Smooth
import PaperFormalization.External.DYZ62Decay
import PaperFormalization.External.GT822Holder

/-!
# Proposition 5.1: proof provider (conditional on GT Cor 8.11, DYZ Lemma 6.2 and GT Thm 8.22)

Proof of the frozen theorem
`PaperFormalization.Section5.section5_reduced_decay_gap_controlled` by the internal theorem
`Internal.section5_reduced_decay_of_inputs` (assembly) with its four premises supplied by Lemma 5.2 and Lemma 5.4 (from GT 8.11 and DYZ), the continuous representative of the inhomogeneous solution
(from GT 8.22), and the unconditional scaled zero-boundary bound `section5_zero_boundary_scaled_bound`, applied to the External inputs
`External.GT811Smooth`, `External.DYZ62Decay` and `External.GT822Holder`. Within the import closure of this proof, only this module imports the External modules.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization
open PaperFormalization.Section5

namespace PaperFormalization.Providers

theorem section5_reduced_decay_gap_controlled_result :
  ∀ (n : ℕ), 2 ≤ n → ∀ (hd : 1 ≤ n - 1) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (σ s δ δ₀ : ℝ), 0 < σ → 0 ≤ s → s ≤ 1 / 2 → 0 < δ → 0 < δ₀ →
  ∃ C : ℝ, 0 < C ∧ ∀ (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ),
  let α := (-((n : ℝ) - 1) +
    Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2
  let α₀ := (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / γ)) / 2
  let a := min α 1
  let a₀ := min α₀ 1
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
    let A := eLpNorm (fun t => v t - average μ₀ v) 2 μ₀
    let A₀ := eLpNorm (fun t => v t - v 0) 2 μ₀
    ∀ (R : ℝ) (hR : 0 < R), R < R₀ / 2 →
      let μR := section5SphereProbability (n - 1) hd R hR
      let w := eLpNorm (fun t => v t - average μR v) 2 μR
      let w₀ := eLpNorm (fun t => v t - v 0) 2 μR
      (p ≠ a → δ ≤ |p - a| → w ≤ ENNReal.ofReal C * (M + A) * ENNReal.ofReal (R ^ min a p)) ∧
      (p = a → w ≤ ENNReal.ofReal C * (M + A) *
        ENNReal.ofReal (R ^ min a p * Real.log (R₀ / R))) ∧
      (p ≠ a₀ → δ₀ ≤ |p - a₀| → w₀ ≤ ENNReal.ofReal C * (M + A₀) *
        ENNReal.ofReal ((ε + R ^ 2) ^ (min a₀ p / 2))) :=
  Internal.section5_reduced_decay_of_inputs
    (Internal.section5_homogeneous_decay_of_inputs External.GT811Smooth External.DYZ62Decay)
    (Internal.section5_zero_mode_decay_of_gt811 External.GT811Smooth)
    (Internal.section5_inhomogeneous_continuous_representative_of_gt822 External.GT822Holder)
    Internal.section5_zero_boundary_scaled_bound

end PaperFormalization.Providers

end
