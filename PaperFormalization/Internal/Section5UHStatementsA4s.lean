module

public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section5QuadraticGap
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5WeightedNorm
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.Order.LeftRightNhds

/-! # Section 5 (Lemma 5.5): statements of the reduced decay estimate and the symmetric thin plus-phase estimate

Proposition definitions (statements only):

* `section5_reduced_decay_statement`: the statement of Proposition 5.1, as in
  `PaperFormalization/Frozen/Section5ReducedDecay.lean` (`section5_reduced_decay_gap_controlled`).
* `thin_plus_phase_symmetric_statement`: the symmetric thin plus-phase estimate.

`section3_local_estimates_statement` is imported from `Section5UHStatementsA5A1`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Statement of Proposition 5.1 (`Frozen/Section5ReducedDecay.lean`), a premise. -/
@[expose] def section5_reduced_decay_statement : Prop :=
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
        ENNReal.ofReal ((ε + R ^ 2) ^ (min a₀ p / 2)))

/-- Symmetric thin plus-phase estimate (thin gap). Centre value 0, C and κ before γ, β after γ, β = β₁ fixed for
n ≥ 3 (route: oddness ⇒ zero sphere means ⇒ first clause of Proposition 5.1 with a = min(α,1) ≥ α(∞) > 0),
and κ ≤ γβ for n = 2. No vertical-derivative bound is needed (first estimate of Theorem 3.1). -/
@[expose] def thin_plus_phase_symmetric_statement : Prop :=
  section5_reduced_decay_statement → section3_local_estimates_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ₀ μ R c₁ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ < 1),
  0 < γ₀ → 0 < c₁ → 0 < θ → θ < 1 → (∀ i, 0 ≤ M i) →
  ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∃ β₁ : ℝ≥0, 0 < β₁ ∧ β₁ ≤ σ ∧ β₁ ≤ θ ∧
  ∀ (γ : ℝ), 0 < γ → γ₀ ≤ γ →
  ∃ β : ℝ≥0, 0 < β ∧ β ≤ β₁ ∧ (3 ≤ n → β = β₁) ∧ κ ≤ γ * (β : ℝ) ∧
  ∀ (ε : ℝ), 0 < ε → ε < R / 4 → ε ≤ R ^ 2 / 16 →
  ∀ (h : Fin 2 → Section4.section4C2Graph (n - 1) R),
  Section3.section3_graph_geometry R c₁ (1 + M 0 + M 1) (fun i => (h i).val) →
  (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  section5_quadratic_gap hR μ hμ σ hσ hσ1 h →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  (W : Set (EuclideanSpace ℝ (Fin n))) =
    Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R →
  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ), 0 ≤ K →
  Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R γ (fun i => (h i).val) g u →
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ i, g i 0 = 0) →
  (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K) →
  ∀ j : Fin (n - 1),
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
    (h i).val (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = (h i).val t) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
    V (a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
        (Q (x - a)).snd))) = -V x) →
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 2),
    |V x| ≤ C * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((β : ℝ) / 2) ∧
    ‖fderiv ℝ V x‖ ≤ C * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2)

end PaperFormalization.Internal
