module

public import PaperFormalization.Internal.Section8StatementsIter

/-! # STEPW-S (Section 8): the oddness sub-contract

`s8_stepws_oddness_statement`: for `V` odd in the coordinate `t_j` (with the graphs even in `t_j`), `C¹`,
bounded by `K`, with `|∇V| ≤ K q^{-s}` on the half gap and `s < 1/2`, the fibre average of `V` over the
flattened cylinder satisfies `|vbar t| ≤ Co · K · ‖t‖ · (ε + ‖t‖²)^{-s}` on `ball 0 (R₀/2)`
(`V` vanishes on the reflection plane `t_j = 0`; integrate `∇V` along the path `τ ↦ (t⁰ + τ t_j e_j)`,
`∫₀¹ (a² + τ² T²)^{-s} dτ ≲ (a² + T²)^{-s}` for `s < 1/2`). Input-free; consumed by the main
STEPW-S composition. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3 PaperFormalization.Section4
  PaperFormalization.Section5

namespace PaperFormalization.Internal.A52

/-- The oddness bound with its constant `Co` (everything after the constant). -/
def s8_stepws_odd_at (n : ℕ) (R₀ c₁ : ℝ) (σ : ℝ≥0) (M : Fin 2 → ℝ) (K s Co : ℝ) : Prop :=
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ R₀ ^ 2 / 16 →
  ∀ (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀),
  Section3.section3_graph_geometry R₀ c₁ (1 + M 0 + M 1) (fun i => (h i).val) →
  (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ →
  ∀ (V : EuclideanSpace ℝ (Fin n) → ℝ),
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
    ‖fderiv ℝ V x‖ ≤ K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-s)) →
  ∀ j : Fin (n - 1),
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    (h i).val (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = (h i).val t) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
    V (a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
        (Q (x - a)).snd))) = -V x) →
  ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2),
    |(2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε))))| ≤
      Co * K * ‖t‖ * (ε + ‖t‖ ^ 2) ^ (-s)

/-- ODD-S (sub-contract of STEPW-S). -/
def s8_stepws_oddness_statement : Prop :=
  ∀ (n : ℕ) (_hn : 2 ≤ n) (R₀ c₁ : ℝ) (σ : ℝ≥0) (M : Fin 2 → ℝ),
    0 < R₀ → 0 < σ → σ < 1 → 0 < c₁ → (∀ i, 0 ≤ M i) →
  ∀ (K s : ℝ), 0 ≤ K → 0 ≤ s → s < 1 / 2 →
  ∃ Co : ℝ, 0 < Co ∧ s8_stepws_odd_at n R₀ c₁ σ M K s Co

end PaperFormalization.Internal.A52

end
