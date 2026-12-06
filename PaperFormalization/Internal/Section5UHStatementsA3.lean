module

public import PaperFormalization.Internal.Section5UHStatementsA3B
public import PaperFormalization.Frozen.Section5QuadraticGap
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5WeightedNorm

/-! Statement of the reduced data bounds (`reduced_data_bounds_statement`) used in the proof of Lemma 5.5. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Reduced data with γ-uniform weighted forcing bounds on the half ball. -/
@[expose] def reduced_data_bounds_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ₀ μ R : ℝ) (σ θ σ' : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ < 1),
  0 < γ₀ → 0 < σ' → σ' ≤ σ → σ' ≤ θ → (∀ i, 0 ≤ M i) →
  ∃ C : ℝ, 0 < C ∧
  ∀ (γ : ℝ) (hγ : 0 < γ), γ₀ ≤ γ →
  ∀ (ε : ℝ) (hε : 0 < ε) (c₁ c₂ : ℝ), 0 < c₁ → 0 < c₂ →
  ∀ (h : Fin 2 → Section4.section4C2Graph (n - 1) R),
  Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val) →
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
  (∀ x ∈ Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 2),
    ‖fderiv ℝ V x‖ ≤ K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ))) →
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, |g i t| ≤ K * ‖t‖ ^ (θ : ℝ)) →
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨Metric.ball 0 (R / 2), Metric.isOpen_ball⟩
  let δ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => ε + (h 0).val t - (h 1).val t
  let X : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin n) := fun t z =>
    a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + (h 1).val t + δ t * (z + ε) / (2 * ε)))
  ∃ (w : ↥(Sobolev.h1_subspace B)) (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (G : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    (w.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) =ᵐ[volume.restrict (Metric.ball 0 (R / 2))]
      (fun t => (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (X t z)) ∧
    section5_is_reduced_solution B (ε / μ) 1 (μ * γ) (div_pos hε hμ) zero_lt_one (mul_pos hμ hγ) w F G ∧
    section5WeightedNorm (ε / μ) (div_pos hε hμ) (σ' : ℝ) (1 / 2) (Metric.ball 0 (R / 2)) F ≤
      ENNReal.ofReal (C * K) ∧
    section5WeightedNorm (ε / μ) (div_pos hε hμ) ((σ' : ℝ) - 1) (1 / 2) (Metric.ball 0 (R / 2)) G ≤
      ENNReal.ofReal (C * K)

end PaperFormalization.Internal
