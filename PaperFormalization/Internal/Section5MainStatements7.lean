module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.H1Membership
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section3AverageL2
public import PaperFormalization.Frozen.Section3Mean
public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3DatumPatch
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section5QuadraticGap
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5WeightedNorm
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Frozen.Section5AffineCoefficients
public import PaperFormalization.Frozen.Section5H10
public import PaperFormalization.Frozen.C11Boundary
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Internal.Section2SepRegularityStatement
public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Connected.Basic
public import PaperFormalization.Internal.Section5L56Statements
public import PaperFormalization.Internal.Section5MainStatements
public import PaperFormalization.Internal.Section5MainStatements2
public import PaperFormalization.Internal.Section5MainStatements3
public import PaperFormalization.Internal.Section5UHStatementsA4s
public import PaperFormalization.Internal.Section5UHStatementsFinal
public import PaperFormalization.Internal.Section5UHStatementsFinalInside

/-! # Theorems 1.1 / 1.5: statements of the intermediate steps (part 7)

Proof-free statements of the intermediate steps of the proofs of Theorems 1.1 and 1.5, together with
the reflection-invariance lemma `inclusion_reflection_invariant_statement`. The statements of Lemma 5.5,
the Section 2 inclusion-regularity theorem, Proposition 5.1 and Lemma 5.6 are imported rather than
restated. Definitions only; nothing here asserts any statement. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Symmetric iteration (Theorem 1.1, μγ ≠ 1, thin core). Initial bound as in the general iteration (first
Section 3 estimate only), then the symmetric step along the mesh for `a := min(α,1)` (`τ ≤ min(σ, β)`). -/
def main_iteration_symmetric_statement : Prop :=
  section5_reduced_decay_statement → section3_local_estimates_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1),
  0 < c₁ → 0 < k₀ → 0 < θ → θ < 1 → (∀ i, 0 ≤ M i) →
  ∀ (γ : ℝ) (hγ : 0 < γ) (β : ℝ≥0) (C₆ K : ℝ), 0 < β → 0 ≤ C₆ → 0 ≤ K → μ * γ ≠ 1 →
  ∃ C : ℝ, 0 < C ∧
  ∀ (ε : ℝ) (hε : 0 < ε), ε < R₀ / 4 → ε ≤ R₀ ^ 2 / 16 →
  ∀ (k : Fin 2 → ℝ), (∀ i, k₀ ≤ k i) →
  ∀ (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀),
  Section3.section3_graph_geometry R₀ c₁ (1 + M 0 + M 1) (fun i => (h i).val) →
  (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  section5_quadratic_gap hR₀ μ hμ σ hσ hσ1 h →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ →
  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (w : ↥(Sobolev.h1_subspace W))
    (V : EuclideanSpace ℝ (Fin n) → ℝ),
  Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R₀ γ (fun i => (h i).val) g w →
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ i, g i 0 = 0) →
  (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R₀) (g i) ≤ ENNReal.ofReal K) →
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, |g i t - g i t'| ≤ K * ‖t - t'‖) →
  l56_package n hn R₀ μ γ ε β C₆ hμ hγ hε a Q h W w k →
  ∀ j : Fin (n - 1),
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    (h i).val (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = (h i).val t) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
    V (a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
        (Q (x - a)).snd))) = -V x) →
  let α := (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ)))) / 2
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
    ‖fderiv ℝ V x‖ ≤ C * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((min α 1 - 1) / 2)

/-- Critical case (Theorem 1.1, μγ = 1, thin core). The symmetric step with `σ' = τ = 1/(N+1) ≤ min(σ,β)/2` up to
`s_N = τ/2`; then split `vbar = v₁ + v₂` with `v₂ ∈ H¹₀(ball(R₀/2))` solving with `G̃₂` only (the reduced Dirichlet problem); Prop 5.1
(i) for `v₁` with weights `(2τ, τ/2)` (`p = 1 + τ`), Prop 5.1 (ii) for `v₂` with weights `(1, 1/2)`
(`p = 1 = a`), `|v₂| ≤ C·(1/k₀+1/k₁)` from `section5_zero_boundary_scaled_bound`; the profile patch estimate with the profile
`ρ ↦ C ρ (1 + (1/k 0 + 1/k 1) log (R₀/ρ))`; the centre gradient estimate first estimate. -/
def main_critical_symmetric_statement : Prop :=
  section5_reduced_decay_statement → section3_local_estimates_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1),
  0 < c₁ → 0 < k₀ → 0 < θ → θ < 1 → (∀ i, 0 ≤ M i) →
  ∀ (γ : ℝ) (hγ : 0 < γ) (β : ℝ≥0) (C₆ K : ℝ), 0 < β → 0 ≤ C₆ → 0 ≤ K → μ * γ = 1 →
  ∃ C : ℝ, 0 < C ∧
  ∀ (ε : ℝ) (hε : 0 < ε), ε < R₀ / 4 → ε ≤ R₀ ^ 2 / 16 →
  ∀ (k : Fin 2 → ℝ), (∀ i, k₀ ≤ k i) →
  ∀ (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀),
  Section3.section3_graph_geometry R₀ c₁ (1 + M 0 + M 1) (fun i => (h i).val) →
  (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  section5_quadratic_gap hR₀ μ hμ σ hσ hσ1 h →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ →
  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (w : ↥(Sobolev.h1_subspace W))
    (V : EuclideanSpace ℝ (Fin n) → ℝ),
  Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R₀ γ (fun i => (h i).val) g w →
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ i, g i 0 = 0) →
  (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R₀) (g i) ≤ ENNReal.ofReal K) →
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, |g i t - g i t'| ≤ K * ‖t - t'‖) →
  l56_package n hn R₀ μ γ ε β C₆ hμ hγ hε a Q h W w k →
  ∀ j : Fin (n - 1),
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    (h i).val (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = (h i).val t) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
    V (a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
        (Q (x - a)).snd))) = -V x) →
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
    ‖fderiv ℝ V x‖ ≤ C * (1 + (1 / k 0 + 1 / k 1) * |Real.log (ε + ‖(Q (x - a)).fst‖ ^ 2)|)

/-- Theorem 1.1 at `sup_{∂Ω}|f| = 1` from the inputs: thin (`ε ≤ R₀²/16`): the setup, then the symmetric iteration
or the critical case by `μγ`, add back the affine gradient (`‖bT‖, |bN| ≤ K`); thick: the thick-regime bound
with `η := R₀²/16`. -/
def thm_upperbound_unit_of_inputs_statement : Prop :=
  section5_physical_reduction_statement → section5_uniform_holder_statement →
  section5_reduced_decay_statement → section3_local_estimates_statement →
  section2_inclusion_holder_statement →
  GT836V12.gt836_variable_statement → dongli_thm26_identity_statement → section2_evans_morrey_statement →
  thm_upperbound_unit_statement

/-- Theorem 1.5 at `sup_{∂Ω}|f| = 1`: as for Theorem 1.1 with the general iteration (needs GT 8.11 for the
vertical derivative bound). -/
def thm_upperbound_2_unit_of_inputs_statement : Prop :=
  section5_physical_reduction_statement → section5_uniform_holder_statement →
  section5_reduced_decay_statement → section3_local_estimates_statement →
  section2_inclusion_holder_statement → Internal.section5_a01_gt811_smooth_statement →
  GT836V12.gt836_variable_statement → dongli_thm26_identity_statement → section2_evans_morrey_statement →
  thm_upperbound_2_unit_statement

/-- `thm_upperbound_of_inputs`: the normalization composed with Theorem 1.1 at `sup_{∂Ω}|f| = 1`. -/
def thm_upperbound_of_inputs_statement : Prop :=
  section5_physical_reduction_statement → section5_uniform_holder_statement →
  section5_reduced_decay_statement → section3_local_estimates_statement →
  section2_inclusion_holder_statement →
  GT836V12.gt836_variable_statement → dongli_thm26_identity_statement → section2_evans_morrey_statement →
  thm_upperbound_statement

/-- `thm_upperbound_2_of_inputs`: the normalization composed with Theorem 1.5 at `sup_{∂Ω}|f| = 1`. -/
def thm_upperbound_2_of_inputs_statement : Prop :=
  section5_physical_reduction_statement → section5_uniform_holder_statement →
  section5_reduced_decay_statement → section3_local_estimates_statement →
  section2_inclusion_holder_statement → Internal.section5_a01_gt811_smooth_statement →
  GT836V12.gt836_variable_statement → dongli_thm26_identity_statement → section2_evans_morrey_statement →
  thm_upperbound_2_statement

/-- Reflection invariance of the inclusion set: under the frozen Theorem 1.1 placement/contact/clearance data, reflection
invariance of `U` forces the closed inclusion set to be reflection invariant, hence `refl x ∈ D₀ ∪ D₁`
for a.e. `x ∈ D₀ ∪ D₁` (the frontier of a bounded Lipschitz domain is Lebesgue-null). The normalization needs this to
transport the a.e.-oddness premise on `u₋` (an `Lp` class on `volume.restrict (D₀ ∪ D₁)`, whose
representative is unconstrained off `D₀ ∪ D₁`) from `u` to `c • u`. -/
def inclusion_reflection_invariant_statement : Prop :=
  ∀ (n : ℕ) (ε : ℝ) (hε : 0 < ε) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (B D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  (∀ i, Bornology.IsBounded (B i : Set (EuclideanSpace ℝ (Fin n)))) →
  (∀ i, IsConnected (B i : Set (EuclideanSpace ℝ (Fin n)))) →
  closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0} →
  (∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) '' (B i : Set (EuclideanSpace ℝ (Fin n)))) →
  (∀ i, Geometry.has_lipschitz_boundary (D i)) →
  (∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω) →
  (∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y) →
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
  ∀ j : Fin (n - 1),
  let refl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x =>
    a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))), (Q (x - a)).snd))
  (∀ x, x ∈ U ↔ refl x ∈ U) →
  (∀ x, x ∈ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) ↔
      refl x ∈ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) ∧
  ∀ᵐ x ∂volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
    refl x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1

end PaperFormalization.Internal

end
