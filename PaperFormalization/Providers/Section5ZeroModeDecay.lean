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
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import PaperFormalization.Internal.Section5ZeroModeOfGT811
import PaperFormalization.External.GT811Smooth

/-!
# Lemma 5.4 zero-mode decay: proof provider (conditional on GT Cor 8.11)

Proof of the frozen theorem
`PaperFormalization.Section5.section5_zero_mode` by the internal theorem
`Internal.section5_zero_mode_decay_of_gt811` (Z04 + T54 assembly) applied to the External input
`External.GT811Smooth`. Only this module imports the External module.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization
open PaperFormalization.Section5

namespace PaperFormalization.Providers

theorem section5_zero_mode_result :
  ∀ (n : ℕ), 2 ≤ n → ∀ (R₀ ε γ : ℝ), 0 < R₀ → ∀ (hε : 0 < ε) (hγ : 0 < γ),
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩
  ∀ u : ↥(Sobolev.h1_subspace B),
  section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u (fun _ => 0) (fun _ => 0) →
  ∃ v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
    ContDiffOn ℝ ∞ v (Metric.ball 0 R₀) ∧
    v =ᵐ[volume.restrict (Metric.ball 0 R₀)] u.val.fst ∧
    ∀ (hd : 1 ≤ n - 1) (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R),
      ρ < R → R < R₀ →
      let α₀ := (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / γ)) / 2
      |average (section5SphereProbability (n - 1) hd ρ hρ) v - v 0| ≤
        ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (α₀ / 2) *
        |average (section5SphereProbability (n - 1) hd R hR) v - v 0| :=
  Internal.section5_zero_mode_decay_of_gt811 External.GT811Smooth

end PaperFormalization.Providers

end
