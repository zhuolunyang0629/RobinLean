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
import PaperFormalization.Providers.Section6ZeroModeDecay

/-! # Lemma 6.1 two-dimensional zero-mode decay

Statement of Lemma 6.1.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization.Section5

namespace PaperFormalization.Section6

theorem section6_zero_mode_2d :
  ∀ (n : ℕ), n = 2 → ∀ (R₀ ε γ : ℝ), 0 < R₀ → ∀ (hε : 0 < ε) (hγ : 0 < γ),
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩
  ∀ u : ↥(Sobolev.h1_subspace B),
  section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u (fun _ => 0) (fun _ => 0) →
  ∃ v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
    ContDiffOn ℝ ∞ v (Metric.ball 0 R₀) ∧
    v =ᵐ[volume.restrict (Metric.ball 0 R₀)] u.val.fst ∧
    ∀ (hd : 1 ≤ n - 1) (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R),
      ρ < R → R < R₀ →
      let α := (-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2
      |average (section5SphereProbability (n - 1) hd ρ hρ) v - v 0| ≤
        (ρ / R) ^ min α 1 *
        |average (section5SphereProbability (n - 1) hd R hR) v - v 0| := by exact Providers.section6_zero_mode_2d_result

end PaperFormalization.Section6

end
