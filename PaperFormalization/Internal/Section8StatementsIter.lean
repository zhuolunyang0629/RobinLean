module

public import PaperFormalization.Internal.Section8StatementsLocal
public import PaperFormalization.Internal.Section5UHStatementsA4s
public import PaperFormalization.Internal.Section5MainStatements5
public import PaperFormalization.Internal.Section5MainStatements6
public import PaperFormalization.Internal.Section5ReducedDecayInterfaces

/-! # Section 8 statements: iteration layer (weighted producers, abstract steps, iterations)

The weighted producers `s8_weighted_symmetric_statement`, `s8_weighted_symmetric_split_statement`, `s8_weighted_general_statement`, the abstract steps
`s8_step_symmetric_statement`, `s8_step_general_statement`, the iterations `s8_iteration_symmetric_statement`,
`s8_critical_symmetric_statement`, `s8_iteration_general_statement`, and their `_of_nodes` forms (the critical one with the split-producer hypothesis).

Namespace `PaperFormalization.Internal.A52` (opened by the modules that prove these statements). Proof-free. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3 PaperFormalization.Section4
  PaperFormalization.Section5

namespace PaperFormalization.Internal.A52

/-! ## Iteration layer (abstract steps, weighted producers, iterations) -/

/-- Weighted producer, symmetric case. Variable package + odd `V` + `|∇V| ≤ K q^{-s}` ⇒ weighted reduced input (no shift); extra term via oddness (`|vbar t| ≲ |t| q^{-s}`). Input-free. -/
def s8_weighted_symmetric_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ : ℝ) (σ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1), 0 < c₁ → (∀ i, 0 ≤ M i) →
  ∀ (γ₀ γbar : ℝ) (β : ℝ≥0) (C₆ K : ℝ), 0 < γ₀ → 0 < β → 0 ≤ C₆ → 0 ≤ K →
  ∀ (σ' s : ℝ), 0 < σ' → σ' ≤ σ → 0 ≤ s → s ≤ 1 / 2 →
  (μ * γbar ≠ 1 → σ' ≤ (β : ℝ) + 2 * s) → (μ * γbar = 1 → σ' ≤ 2 * s) →
  ∃ X : ℝ, 0 ≤ X ∧
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ R₀ ^ 2 / 16 →
  ∀ (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀),
  Section3.section3_graph_geometry R₀ c₁ (1 + M 0 + M 1) (fun i => (h i).val) →
  (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  section5_quadratic_gap hR₀ μ hμ σ hσ hσ1 h →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ →
  ∀ (w : ↥(Sobolev.h1_subspace W)) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (Γ : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  s8FaceBonding R₀ γ₀ K Γ →
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
    ‖fderiv ℝ V x‖ ≤ K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-s)) →
  ∀ (κ₂ : ℝ), 0 ≤ κ₂ → κ₂ ≤ K →
  s8Pkg n hn R₀ μ γbar ε β C₆ κ₂ hμ hε a Q h W w Γ →
  ∀ j : Fin (n - 1),
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    (h i).val (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = (h i).val t) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
    V (a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
        (Q (x - a)).snd))) = -V x) →
  s8WeightedInput n μ R₀ γbar ε hμ hε σ' s X a Q (fun i => (h i).val) V (fun _ => 0)

/-- Split weighted producer for the critical symmetric iteration: the binders of `s8_weighted_symmetric_statement` with the two `σ'`-mode premises
replaced by `s < 1 / 2`, and the output shape of `main_reduced_weighted_statement` (the split forcing that
`section5_crit_reduced` consumes): `G₁ = μ⁻¹(G̃₁ + extra)` weighted at `(σ' − 1, s)` (oddness: `|extra| ≲ |t|² q^{-s}`),
`G₂ = μ⁻¹ G̃₂` with the pointwise critical bound `μ⁻¹ κ₂ ‖t‖` at `μγ̄ = 1`. Input-free. -/
def s8_weighted_symmetric_split_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ : ℝ) (σ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1), 0 < c₁ → (∀ i, 0 ≤ M i) →
  ∀ (γ₀ γbar : ℝ) (β : ℝ≥0) (C₆ K : ℝ), 0 < γ₀ → 0 < β → 0 ≤ C₆ → 0 ≤ K →
  ∀ (σ' s : ℝ), 0 < σ' → σ' ≤ σ → 0 ≤ s → s < 1 / 2 →
  ∃ X : ℝ, 0 ≤ X ∧
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ R₀ ^ 2 / 16 →
  ∀ (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀),
  Section3.section3_graph_geometry R₀ c₁ (1 + M 0 + M 1) (fun i => (h i).val) →
  (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  section5_quadratic_gap hR₀ μ hμ σ hσ hσ1 h →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ →
  ∀ (w : ↥(Sobolev.h1_subspace W)) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (Γ : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  s8FaceBonding R₀ γ₀ K Γ →
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
    ‖fderiv ℝ V x‖ ≤ K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-s)) →
  ∀ (κ₂ : ℝ), 0 ≤ κ₂ → κ₂ ≤ K →
  s8Pkg n hn R₀ μ γbar ε β C₆ κ₂ hμ hε a Q h W w Γ →
  ∀ j : Fin (n - 1),
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    (h i).val (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = (h i).val t) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
    V (a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
        (Q (x - a)).snd))) = -V x) →
  let B' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) := ⟨Metric.ball 0 (R₀ / 2), Metric.isOpen_ball⟩
  ∃ (hγ : 0 < γbar) (vb : ↥(Sobolev.h1_subspace B'))
    (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (G₁ G₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    (vb.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) =ᵐ[volume.restrict (Metric.ball 0 (R₀ / 2))]
      (fun t => (2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε)))))) ∧
    section5_is_reduced_solution B' (ε / μ) 1 (μ * γbar) (div_pos hε hμ) zero_lt_one (mul_pos hμ hγ) vb F
      (fun t => G₁ t + G₂ t) ∧
    MemLp F 2 (volume.restrict (Metric.ball 0 (R₀ / 2))) ∧
    MemLp G₁ 2 (volume.restrict (Metric.ball 0 (R₀ / 2))) ∧
    MemLp G₂ 2 (volume.restrict (Metric.ball 0 (R₀ / 2))) ∧
    section5WeightedNorm (ε / μ) (div_pos hε hμ) σ' s (Metric.ball 0 (R₀ / 2)) F ≤ ENNReal.ofReal X ∧
    section5WeightedNorm (ε / μ) (div_pos hε hμ) (σ' - 1) s (Metric.ball 0 (R₀ / 2)) G₁ ≤ ENNReal.ofReal X ∧
    (μ * γbar = 1 → ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2)),
      |G₂ t| ≤ μ⁻¹ * κ₂ * ‖t‖)

/-- Weighted producer, general case. Variable package + `|∇V| ≤ K q^{-s}` ⇒ weighted reduced input: first-order mode (`σ' ≤ 2s`, no shift) or corrected mode (`μγ̄ ≠ 1`, shift `ℓ = (2μ − 2/γ̄)⁻¹⟨∇c(0), t⟩ vbar(0)`). Input-free. -/
def s8_weighted_general_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ : ℝ) (σ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1), 0 < c₁ → (∀ i, 0 ≤ M i) →
  ∀ (γ₀ γbar : ℝ) (β : ℝ≥0) (C₆ K : ℝ), 0 < γ₀ → 0 < β → 0 ≤ C₆ → 0 ≤ K →
  ∀ (σ' s : ℝ), 0 < σ' → σ' ≤ σ → 0 ≤ s → s ≤ 1 / 2 →
  (σ' ≤ 2 * s ∨ (μ * γbar ≠ 1 ∧ s < 1 / 2 ∧ σ' ≤ (β : ℝ) + 2 * s)) →
  ∃ X L₀ : ℝ, 0 ≤ X ∧ 0 ≤ L₀ ∧
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ R₀ ^ 2 / 16 →
  ∀ (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀),
  Section3.section3_graph_geometry R₀ c₁ (1 + M 0 + M 1) (fun i => (h i).val) →
  (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  section5_quadratic_gap hR₀ μ hμ σ hσ hσ1 h →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ →
  ∀ (w : ↥(Sobolev.h1_subspace W)) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (Γ : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  s8FaceBonding R₀ γ₀ K Γ →
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
    ‖fderiv ℝ V x‖ ≤ K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-s)) →
  ∀ (κ₂ : ℝ), 0 ≤ κ₂ → κ₂ ≤ K →
  s8Pkg n hn R₀ μ γbar ε β C₆ κ₂ hμ hε a Q h W w Γ →
  ∃ ℓ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, (∀ t, |ℓ t| ≤ L₀ * ‖t‖) ∧
    s8WeightedInput n μ R₀ γbar ε hμ hε σ' s X a Q (fun i => (h i).val) V ℓ

/-- Abstract symmetric step (proof = `section5_main_step_symmetric_of_core` with `hsol`/`hS3C` replaced by `s8CentreGradient` and the weighted-producer output by `s8WeightedInput`). Input: Proposition 5.1. -/
def s8_step_symmetric_statement : Prop :=
  section5_reduced_decay_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ : ℝ) (M : Fin 2 → ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀),
  0 < c₁ → (∀ i, 0 ≤ M i) →
  ∀ (γbar K C₁ C₂ X L₀ : ℝ), 0 < γbar → 0 ≤ K → 0 ≤ X → 0 ≤ L₀ →
  ∀ (σ' s δ : ℝ), 0 < σ' → σ' < 1 → 0 ≤ s → s ≤ 1 / 2 → 0 < δ →
  let α := (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γbar)))) / 2
  let p := 1 + σ' - 2 * s
  δ ≤ |p - min α 1| →
  ∃ C : ℝ, 0 < C ∧
  ∀ (ε : ℝ) (hε : 0 < ε), ε < R₀ / 4 → ε ≤ R₀ ^ 2 / 16 →
  ∀ (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  Section3.section3_graph_geometry R₀ c₁ (1 + M 0 + M 1) h →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (V : EuclideanSpace ℝ (Fin n) → ℝ),
  ContDiffOn ℝ 1 V (Section3.section3GapSet Set.univ a Q ε R₀ h 0 R₀) →
  (∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ h 0 R₀, |V x| ≤ K) →
  s8CentreGradient n a Q ε R₀ h V K C₁ C₂ →
  s8WeightedInput n μ R₀ γbar ε hμ hε σ' s X a Q h V (fun _ => 0) →
  ∀ j : Fin (n - 1),
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    h i (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = h i t) →
  (∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ h 0 R₀,
    V (a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
        (Q (x - a)).snd))) = -V x) →
  (∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ h 0 (R₀ / 2),
    ‖fderiv ℝ V x‖ ≤ K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-s)) →
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ h 0 (R₀ / 2),
    ‖fderiv ℝ V x‖ ≤ C * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((min (min α 1) p - 1) / 2)

/-- Abstract general step (pattern `section5_main_step_general_of_core`; second centre estimate; tangential shift absorbed in the vertical deviation). Input: Proposition 5.1. -/
def s8_step_general_statement : Prop :=
  section5_reduced_decay_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ : ℝ) (M : Fin 2 → ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀),
  0 < c₁ → (∀ i, 0 ≤ M i) →
  ∀ (γbar K C₁ C₂ X L₀ : ℝ), 0 < γbar → 0 ≤ K → 0 ≤ X → 0 ≤ L₀ →
  ∀ (σ' s δ : ℝ), 0 < σ' → σ' < 1 → 0 ≤ s → s ≤ 1 / 2 → 0 < δ →
  let α₀ := (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γbar))) / 2
  let p := 1 + σ' - 2 * s
  δ ≤ |p - min α₀ 1| →
  ∃ C : ℝ, 0 < C ∧
  ∀ (ε : ℝ) (hε : 0 < ε), ε < R₀ / 4 → ε ≤ R₀ ^ 2 / 16 →
  ∀ (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  Section3.section3_graph_geometry R₀ c₁ (1 + M 0 + M 1) h →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (V : EuclideanSpace ℝ (Fin n) → ℝ),
  ContDiffOn ℝ 1 V (Section3.section3GapSet Set.univ a Q ε R₀ h 0 R₀) →
  (∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ h 0 R₀, |V x| ≤ K) →
  s8CentreGradient n a Q ε R₀ h V K C₁ C₂ →
  ∀ ℓ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, (∀ t, |ℓ t| ≤ L₀ * ‖t‖) →
  s8WeightedInput n μ R₀ γbar ε hμ hε σ' s X a Q h V ℓ →
  (∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ h 0 (3 * R₀ / 8),
    |fderiv ℝ V x (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))| ≤ K) →
  (∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ h 0 (R₀ / 2),
    ‖fderiv ℝ V x‖ ≤ K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-s)) →
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ h 0 (R₀ / 2),
    ‖fderiv ℝ V x‖ ≤ C * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((min (min α₀ 1) p - 1) / 2)

/-- Symmetric thin core, `μγ̄ ≠ 1` (pattern `Section5MainIterSym`). Inputs: Proposition 5.1, Dong 2.7. -/
def s8_iteration_symmetric_statement : Prop :=
  section5_reduced_decay_statement → section3_dong27_laminate_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1),
  0 < c₁ → 0 < k₀ → 0 < θ → θ < 1 → (∀ i, 0 ≤ M i) →
  ∀ (γ₀ γbar : ℝ) (β : ℝ≥0) (C₆ K : ℝ), 0 < γ₀ → 0 < γbar → 0 < β → 0 ≤ C₆ → 0 ≤ K →
  μ * γbar ≠ 1 →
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
  ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (w : ↥(Sobolev.h1_subspace W))
    (V : EuclideanSpace ℝ (Fin n) → ℝ),
  s8FaceBonding R₀ γ₀ K Γ →
  s8LocalSol n hn W hb hl a Q ε R₀ Γ (fun i => (h i).val) g w →
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ i, g i 0 = 0) →
  (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R₀) (g i) ≤ ENNReal.ofReal K) →
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, |g i t - g i t'| ≤ K * ‖t - t'‖) →
  s8Pkg n hn R₀ μ γbar ε β C₆ (C₆ * (1 / k 0 + 1 / k 1)) hμ hε a Q h W w Γ →
  ∀ j : Fin (n - 1),
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    (h i).val (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = (h i).val t) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
    V (a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
        (Q (x - a)).snd))) = -V x) →
  let α := (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γbar)))) / 2
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
    ‖fderiv ℝ V x‖ ≤ C * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((min α 1 - 1) / 2)

/-- Symmetric critical thin core, `μγ̄ = 1` (pattern `Section5MainCrit`: `v₁ + v₂` split, `Section5MainDir`, zero-boundary bound, patch `L²` bound from the sphere profile). Inputs: Proposition 5.1, Dong 2.7. -/
def s8_critical_symmetric_statement : Prop :=
  section5_reduced_decay_statement → section3_dong27_laminate_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1),
  0 < c₁ → 0 < k₀ → 0 < θ → θ < 1 → (∀ i, 0 ≤ M i) →
  ∀ (γ₀ γbar : ℝ) (β : ℝ≥0) (C₆ K : ℝ), 0 < γ₀ → 0 < γbar → 0 < β → 0 ≤ C₆ → 0 ≤ K →
  μ * γbar = 1 →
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
  ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (w : ↥(Sobolev.h1_subspace W))
    (V : EuclideanSpace ℝ (Fin n) → ℝ),
  s8FaceBonding R₀ γ₀ K Γ →
  s8LocalSol n hn W hb hl a Q ε R₀ Γ (fun i => (h i).val) g w →
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ i, g i 0 = 0) →
  (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R₀) (g i) ≤ ENNReal.ofReal K) →
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, |g i t - g i t'| ≤ K * ‖t - t'‖) →
  s8Pkg n hn R₀ μ γbar ε β C₆ (C₆ * (1 / k 0 + 1 / k 1)) hμ hε a Q h W w Γ →
  ∀ j : Fin (n - 1),
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    (h i).val (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = (h i).val t) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
    V (a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
        (Q (x - a)).snd))) = -V x) →
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
    ‖fderiv ℝ V x‖ ≤ C * (1 + (1 / k 0 + 1 / k 1) * |Real.log (ε + ‖(Q (x - a)).fst‖ ^ 2)|)

/-- General thin core, `n ≥ 3`, all three regimes in `γ̄` (first-order steps; corrected steps for `α₀ ≥ 1`). Inputs: Proposition 5.1, Dong 2.7, GT 8.11. -/
def s8_iteration_general_statement : Prop :=
  section5_reduced_decay_statement → section3_dong27_laminate_statement →
  Internal.section5_a01_gt811_smooth_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n), 3 ≤ n →
  ∀ (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1),
  0 < c₁ → 0 < k₀ → 0 < θ → θ < 1 → (∀ i, 0 ≤ M i) →
  ∀ (γ₀ γbar : ℝ) (β : ℝ≥0) (C₆ K : ℝ), 0 < γ₀ → 0 < γbar → 0 < β → 0 ≤ C₆ → 0 ≤ K →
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
  ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (w : ↥(Sobolev.h1_subspace W))
    (V : EuclideanSpace ℝ (Fin n) → ℝ),
  s8FaceBonding R₀ γ₀ K Γ →
  s8LocalSol n hn W hb hl a Q ε R₀ Γ (fun i => (h i).val) g w →
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ i, g i 0 = 0) →
  (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R₀) (g i) ≤ ENNReal.ofReal K) →
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, |g i t - g i t'| ≤ K * ‖t - t'‖) →
  ∀ (κ₂ : ℝ), 0 ≤ κ₂ → κ₂ ≤ K →
  s8Pkg n hn R₀ μ γbar ε β C₆ κ₂ hμ hε a Q h W w Γ →
  let α₀ := (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γbar))) / 2
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
    ‖fderiv ℝ V x‖ ≤ C * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((min α₀ 1 - 1) / 2)

/-! ## `_of_nodes` forms -/

/-- `s8_iteration_symmetric_statement` from `s8_weighted_symmetric_statement`, `s8_step_symmetric_statement`, `s8_centre_gradient_statement`, `s8_grad_start_statement`. -/
def s8_iteration_symmetric_of_nodes_statement : Prop :=
  s8_weighted_symmetric_statement → s8_step_symmetric_statement → s8_centre_gradient_statement →
    s8_grad_start_statement → s8_iteration_symmetric_statement

/-- `s8_critical_symmetric_statement` from `s8_weighted_symmetric_statement`, the split producer (split forcing for `section5_crit_reduced`), `s8_step_symmetric_statement`, `s8_centre_gradient_statement`, `s8_grad_start_statement` and the
proved reduced-level Dirichlet reduction, zero-boundary bound and patch `L²` bound. (The statement carries the split-producer hypothesis.) -/
def s8_critical_symmetric_of_nodes_statement : Prop :=
  s8_weighted_symmetric_statement → s8_weighted_symmetric_split_statement → s8_step_symmetric_statement →
    s8_centre_gradient_statement → s8_grad_start_statement → reduced_dirichlet_exists_statement →
    section5_zero_boundary_scaled_bound_statement → patch_l2_from_profile_statement →
    s8_critical_symmetric_statement

/-- `s8_iteration_general_statement` from `s8_weighted_general_statement`, `s8_step_general_statement`, `s8_centre_gradient_statement`, `s8_grad_start_statement`, `s8_vertical_bound_statement`. -/
def s8_iteration_general_of_nodes_statement : Prop :=
  s8_weighted_general_statement → s8_step_general_statement → s8_centre_gradient_statement →
    s8_grad_start_statement → s8_vertical_bound_statement → s8_iteration_general_statement

end PaperFormalization.Internal.A52

end
