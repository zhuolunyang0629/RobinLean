module

public import PaperFormalization.Internal.Section5MainStatements7
public import PaperFormalization.Internal.Section6ReducedStatement
public import PaperFormalization.Internal.Section6MainStatements

/-! # Theorem 1.4 statements (Section6MainStatements2)

Proof-free statements for Theorem 1.4:

* `main_iteration_general2_statement`: the general iteration (`main_iteration_general_statement`) with `3 ≤ n →`
  removed and `(3 ≤ n ∨ μ * γ ≠ 1) →` inserted after `0 ≤ K →`;
* `main_critical_general2_statement`: the critical case (`main_critical_symmetric_statement`) with the inputs
  Proposition 6.2 (gap-controlled) and GT 8.11 added, `n = 2 →` after `(hn : 2 ≤ n)`, and the
  symmetry block (`∀ j : Fin (n - 1)` with its two premises) deleted;
* the unit-datum and final shapes: the input lists of the Theorem 1.5 versions with Proposition 6.2 inserted after
  Proposition 5.1.

Definitions only; nothing here asserts any statement. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Iteration for Theorem 1.4 (μγ ≠ 1, thin core; also Theorem 1.5's iteration). The general iteration uses `3 ≤ n` only at
`μγ = 1`; for `n = 2`, `μγ ≠ 1` the same mesh iteration applies (`α₀ = α` at `n = 2`). -/
def main_iteration_general2_statement : Prop :=
  section5_reduced_decay_statement → section3_local_estimates_statement →
  Internal.section5_a01_gt811_smooth_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n)
    (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1),
  0 < c₁ → 0 < k₀ → 0 < θ → θ < 1 → (∀ i, 0 ≤ M i) →
  ∀ (γ : ℝ) (hγ : 0 < γ) (β : ℝ≥0) (C₆ K : ℝ), 0 < β → 0 ≤ C₆ → 0 ≤ K →
  (3 ≤ n ∨ μ * γ ≠ 1) →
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
  let α₀ := (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γ))) / 2
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
    ‖fderiv ℝ V x‖ ≤ C * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((min α₀ 1 - 1) / 2)

/-- Critical case for Theorem 1.4 (n = 2, μγ = 1, thin core, no symmetry). General steps along the mesh to
`|∇V| ≤ K' q^{-τ/2}`; split `vbar = v₁ + v₂` (Dirichlet existence); `v₂` by Proposition 6.2(ii) with `|v₂(0)| ≤ Cκ`;
`v₁` by Proposition 5.1(iii) or 6.2(i); the pointed profile through the patch `L²` bound and the second Section 3 centre gradient estimate
(vertical-derivative bound, GT 8.11). -/
def main_critical_general2_statement : Prop :=
  section5_reduced_decay_statement → section6_reduced_decay_2d_gap_controlled_statement →
  section3_local_estimates_statement → Internal.section5_a01_gt811_smooth_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n), n = 2 →
  ∀ (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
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
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
    ‖fderiv ℝ V x‖ ≤ C * (1 + (1 / k 0 + 1 / k 1) * |Real.log (ε + ‖(Q (x - a)).fst‖ ^ 2)|)

/-- Theorem 1.4 at `sup_{∂Ω}|f| = 1` from the inputs: thin (`ε ≤ R₀²/16`): setup, then the iteration
(`μγ ≠ 1`) or the critical case (`μγ = 1`), add back the affine gradient; thick: thick case with `η := R₀²/16`. -/
def thm_upperbound_3_unit_of_inputs_statement : Prop :=
  section5_physical_reduction_statement → section5_uniform_holder_statement →
  section5_reduced_decay_statement → section6_reduced_decay_2d_gap_controlled_statement →
  section3_local_estimates_statement →
  section2_inclusion_holder_statement → Internal.section5_a01_gt811_smooth_statement →
  GT836V12.gt836_variable_statement → dongli_thm26_identity_statement → section2_evans_morrey_statement →
  thm_upperbound_3_unit_statement

/-- Theorem 1.4 from the inputs (`thm_upperbound_3_of_inputs`): normalization composed with the unit-datum theorem. -/
def thm_upperbound_3_of_inputs_statement : Prop :=
  section5_physical_reduction_statement → section5_uniform_holder_statement →
  section5_reduced_decay_statement → section6_reduced_decay_2d_gap_controlled_statement →
  section3_local_estimates_statement →
  section2_inclusion_holder_statement → Internal.section5_a01_gt811_smooth_statement →
  GT836V12.gt836_variable_statement → dongli_thm26_identity_statement → section2_evans_morrey_statement →
  thm_upperbound_3_statement

end PaperFormalization.Internal

end
