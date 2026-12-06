module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5WeightedNorm
public import PaperFormalization.Frozen.Section5H10
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.Order.LeftRightNhds

/-! # Section 5: premise propositions for the proof of Proposition 5.1

Each definition is a proposition used only as a premise (or as a proof target); nothing here asserts it.

* `section5_homogeneous_decay_statement`: the frozen Lemma 5.2 statement (the statement of
  `PaperFormalization/Frozen/Section5HomogeneousDecay.lean`, the type of `section5_homogeneous_decay`).
* `section5_zero_mode_statement`: the frozen Lemma 5.4 statement (the statement of `Frozen/Section5ZeroModeDecay.lean`).
* `section5_inhomogeneous_continuous_representative_statement`: the continuous representative of an inhomogeneous reduced solution (Appendix B of the source, local
  notations expanded).
* `section5_zero_boundary_scaled_bound_statement`: Lemma 5.3 transported to `B_R` by dilation, with the constant chosen
  before `ε, γ, R` and the factor `R ^ (1 + σ - 2 s)` ((v2_control) in the source).
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section5

/-- The frozen Lemma 5.2 proposition (premise only). -/
@[expose] def section5_homogeneous_decay_statement : Prop :=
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
          eLpNorm (fun t => v t - average μR v) 2 μR

/-- The frozen Lemma 5.4 proposition (premise only). -/
@[expose] def section5_zero_mode_statement : Prop :=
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
        |average (section5SphereProbability (n - 1) hd R hR) v - v 0|

/-- The continuous representative of an inhomogeneous reduced solution (premise only). -/
@[expose] def section5_inhomogeneous_continuous_representative_statement : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
  ∀ (R ε γ σ s : ℝ), 0 < R → ∀ (hε : 0 < ε) (hγ : 0 < γ),
  0 < σ → 0 ≤ s → s ≤ 1 / 2 →
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  ∀ (u : ↥(Sobolev.h1_subspace B)) (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (G : EuclideanSpace ℝ (Fin d) → ℝ),
  section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u F G →
  section5WeightedNorm ε hε σ s (Metric.ball 0 R) F < ⊤ →
  section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 R) G < ⊤ →
  ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn v (Metric.ball 0 R) ∧
    v =ᵐ[volume.restrict (Metric.ball 0 R)] u.val.fst

/-- The scaled zero-boundary bound (proof target). -/
@[expose] def section5_zero_boundary_scaled_bound_statement : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (σ s : ℝ), 0 < σ → 0 ≤ s → s ≤ 1 / 2 →
  ∃ C : ℝ, 0 < C ∧ ∀ (ε γ R : ℝ) (hε : 0 < ε) (hγ : 0 < γ), 0 < R →
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  ∀ (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (G : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace B)),
    section5_mem_h10 B u → section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u F G →
    section5WeightedNorm ε hε σ s (Metric.ball 0 R) F < (∞ : ℝ≥0∞) →
    section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 R) G < (∞ : ℝ≥0∞) →
    eLpNorm u.val.fst ∞ (volume.restrict (Metric.ball 0 R)) ≤
      ENNReal.ofReal C * (section5WeightedNorm ε hε σ s (Metric.ball 0 R) F +
        section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 R) G) *
        ENNReal.ofReal (R ^ (1 + σ - 2 * s))

end PaperFormalization.Internal

end
