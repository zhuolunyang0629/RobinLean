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
import PaperFormalization.Providers.Section5HomogeneousDecay

/-! # Lemma 5.2 including the outer sphere trace

Statement of Lemma 5.2.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Section5

theorem section5_homogeneous_decay :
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
          eLpNorm (fun t => v t - average μR v) 2 μR := by exact Providers.section5_homogeneous_decay_result

end PaperFormalization.Section5

end
