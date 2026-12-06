module

public import PaperFormalization.Internal.Section5UHStatementsA4s
public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section5QuadraticGap

/-! # The general thin plus-phase estimate of Lemma 5.5 as a proposition

`thin_plus_phase_general_statement` states the amplitude and weighted gradient bound in the thin gap.
Its premises are not redefined: `section5_reduced_decay_statement` comes from `Section5UHStatementsA4s`,
`section3_local_estimates_statement` from `Section5UHStatementsA5A1`, Gilbarg–Trudinger Theorem 8.11 from
`Section5HomogeneousRepOfGT811Statement`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- General thin plus-phase estimate (thin gap). Amplitude around the centre value and weighted gradient,
β after γ, C after γ. -/
def thin_plus_phase_general_statement : Prop :=
  section5_reduced_decay_statement → section3_local_estimates_statement →
  Internal.section5_a01_gt811_smooth_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ₀ μ R c₁ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ < 1),
  0 < γ₀ → 0 < c₁ → 0 < θ → θ < 1 → (∀ i, 0 ≤ M i) →
  ∀ (γ : ℝ), 0 < γ → γ₀ ≤ γ →
  ∃ β : ℝ≥0, 0 < β ∧ β ≤ σ ∧ β ≤ θ ∧ ∃ C : ℝ, 0 < C ∧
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
  ∃ c₀ : ℝ, |c₀| ≤ K ∧
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 2),
    |V x - c₀| ≤ C * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((β : ℝ) / 2) ∧
    ‖fderiv ℝ V x‖ ≤ C * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2)

end PaperFormalization.Internal

end
