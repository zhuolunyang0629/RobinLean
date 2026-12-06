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
public import PaperFormalization.Internal.Section5DYZ62Statement
public import PaperFormalization.Internal.Section5HomogeneousDecayOfInputs
import PaperFormalization.External.GT811Smooth
import PaperFormalization.External.DYZ62Decay

/-!
# Lemma 5.2 homogeneous decay: proof provider (conditional on GT Cor 8.11 and DYZ Lemma 6.2)

Proof of the frozen theorem
`PaperFormalization.Section5.section5_homogeneous_decay` by the internal theorem
`Internal.section5_homogeneous_decay_of_inputs` (assembly of the representative and decay steps) applied to the External inputs
`External.GT811Smooth` and `External.DYZ62Decay`. Only this module imports the External modules.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization
open PaperFormalization.Section5

namespace PaperFormalization.Providers

theorem section5_homogeneous_decay_result :
  ∀ (n : ℕ), 2 ≤ n → ∀ (hd : 1 ≤ n - 1) (R₀ ε γ : ℝ)
    (hR₀ : 0 < R₀) (hε : 0 < ε) (hγ : 0 < γ),
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩
  ∀ u : ↥(Sobolev.h1_subspace B),
  section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u (fun _ => 0) (fun _ => 0) →
  ∃ v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
    ContDiffOn ℝ ∞ v (Metric.ball 0 R₀) ∧
    v =ᵐ[volume.restrict (Metric.ball 0 R₀)] u.val.fst ∧
    MemLp v 2 (section5SphereProbability (n - 1) hd R₀ hR₀) ∧
    Tendsto (fun r : ℝ => eLpNorm
      (fun θ : EuclideanSpace ℝ (Fin (n - 1)) => v (r • θ) - v (R₀ • θ)) 2
      (section5SphereProbability (n - 1) hd 1 zero_lt_one))
      (𝓝[<] R₀) (𝓝 0) ∧
    ∀ (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R), ρ < R → R ≤ R₀ →
      let α := (-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2
      let μρ := section5SphereProbability (n - 1) hd ρ hρ
      let μR := section5SphereProbability (n - 1) hd R hR
      eLpNorm (fun t => v t - average μρ v) 2 μρ ≤
        ENNReal.ofReal ((ρ / R) ^ min α 1) *
          eLpNorm (fun t => v t - average μR v) 2 μR :=
  Internal.section5_homogeneous_decay_of_inputs External.GT811Smooth External.DYZ62Decay

end PaperFormalization.Providers

end
