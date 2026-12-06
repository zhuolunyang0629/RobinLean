module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5SphereProbability
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.Order.LeftRightNhds

/-! # The DYZ Lemma 6.2 proposition, as a premise

`section5_dyz62_statement` is the body of `dyz62_literal_statement` (Appendix B of the source)
with the local notations for the open sets and the Euclidean space of dimension `n - 1` expanded.
It is only ever used as a hypothesis; nothing here asserts it. -/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Section5
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

/-- The DYZ Lemma 6.2 source proposition (`dyz62_literal_statement`), used only as a premise. -/
@[expose] def section5_dyz62_statement : Prop := ∀ (n : ℕ), 2 ≤ n →
  ∀ (hd : 1 ≤ n - 1) (R₀ ε γ : ℝ) (hR₀ : 0 < R₀) (hε : 0 < ε) (hγ : 0 < γ),
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) := ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩
  ∀ (u : ↥(Sobolev.h1_subspace B)) (v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u (fun _ => 0) (fun _ => 0) →
  ContinuousOn v (Metric.ball 0 R₀) →
  v =ᵐ[volume.restrict (Metric.ball 0 R₀)] u.val.fst →
  MemLp v 2 (section5SphereProbability (n - 1) hd R₀ hR₀) →
  Tendsto (fun r : ℝ => eLpNorm
    (fun θ : EuclideanSpace ℝ (Fin (n - 1)) => v (r • θ) - v (R₀ • θ)) 2
    (section5SphereProbability (n - 1) hd 1 zero_lt_one)) (𝓝[<] R₀) (𝓝 0) →
  ∀ (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R), ρ < R → R ≤ R₀ →
    let α := (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2
    let νρ := section5SphereProbability (n - 1) hd ρ hρ
    let νR := section5SphereProbability (n - 1) hd R hR
    eLpNorm (fun t => v t - average νρ v) 2 νρ ≤
      ENNReal.ofReal ((ρ / R) ^ min α 1) * eLpNorm (fun t => v t - average νR v) 2 νR

end PaperFormalization.Internal

end
