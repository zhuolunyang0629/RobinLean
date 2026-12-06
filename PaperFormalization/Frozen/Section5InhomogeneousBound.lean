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
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5H10
import PaperFormalization.Providers.Section5InhomogeneousBound

/-! # Lemma 5.3 with nonnegative s

Statement of Lemma 5.3.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Section5

theorem section5_inhomogeneous_nonnegative_s :
  ∀ (n : ℕ), 2 ≤ n → ∀ (σ s : ℝ), 0 < σ → 0 ≤ s → s ≤ 1 / 2 →
  ∃ C : ℝ, 0 < C ∧ ∀ (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ),
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  ∀ (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (G : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace B)),
    section5_mem_h10 B u → section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u F G →
    section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < (∞ : ℝ≥0∞) →
    section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < (∞ : ℝ≥0∞) →
    eLpNorm u.val.fst ∞ (volume.restrict (Metric.ball 0 1)) ≤
      ENNReal.ofReal C * (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F +
        section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G) := by exact Providers.section5_inhomogeneous_nonnegative_s_result

end PaperFormalization.Section5

end
