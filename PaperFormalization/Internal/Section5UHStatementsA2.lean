module

public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement

/-! Statement of the vertical derivative bound (`vertical_derivative_bound_statement`) used in the proof of
Lemma 5.5. The premise `section3_local_estimates_statement` is imported from `Section5UHStatementsA5A1` and the Gilbarg–Trudinger Theorem 8.11
premise (`section5_a01_gt811_smooth_statement`) from `Section5HomogeneousRepOfGT811Statement`; neither is
redefined here. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Vertical derivative bound (general clause only). Bounded vertical derivative in the thin gap: GT 8.11
smoothness, pointwise Robin condition on the faces, classical maximum principle for ∂ₙV. -/
@[expose] def vertical_derivative_bound_statement : Prop :=
  section3_local_estimates_statement → Internal.section5_a01_gt811_smooth_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (θ : ℝ≥0), 0 < θ → θ < 1 →
  ∀ (γ₀ R c₁ c₂ : ℝ), 0 < γ₀ → 0 < R → 0 < c₁ → 0 < c₂ →
  ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ), γ₀ ≤ γ →
  ∀ (ε : ℝ), 0 < ε → ε < R / 4 → ε ≤ R ^ 2 / 16 →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  Section3.section3_graph_geometry R c₁ c₂ h →
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R h 0 R →
  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ), 0 ≤ K →
  Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u →
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ i, g i 0 = 0) →
  (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K) →
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R h 0 (3 * R / 8),
    |fderiv ℝ V x (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))| ≤ C * K

end PaperFormalization.Internal
