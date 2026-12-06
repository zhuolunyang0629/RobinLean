module

public import PaperFormalization.Internal.Section8StatementsIter
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The critical symmetric iteration (Section 8; copy of the symmetric iteration chain): the gradient-bound predicate, start (the initial gradient bound) and one step (the weighted symmetric step + the abstract symmetric step)

`s8critvs_bound … C e` is the conclusion shape of `A52.s8_iteration_symmetric_statement` after `∃ C`
(without the final `let α`): `|∇V| ≤ C q^e` on `Ω_{R₀/2}` for all thin symmetric variable data. The start
is the initial gradient bound at `Kg * K`; one step enlarges `K` to `K'' = max (max K K') (C₆ (1/k₀ + 1/k₀))` (so that
`κ₂ = C₆ (1/k₀' + 1/k₁') ≤ K''`), takes `C₁ C₂` from the centre-gradient estimate and `X` from the weighted symmetric step at `K''`, then the abstract symmetric step. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5 PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- The gradient bound `|∇V| ≤ C q^e` on `Ω_{R₀/2}` for all thin symmetric variable data. -/
def s8critvs_bound (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1)
    (γ₀ γbar : ℝ) (β : ℝ≥0) (C₆ K C e : ℝ) : Prop :=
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
    ‖fderiv ℝ V x‖ ≤ C * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ e

/-- Monotonicity of the face-bonding class in `Λ`. -/
theorem s8critvs_faceBonding_mono {d : ℕ} {R γ₀ Λ Λ' : ℝ} {Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΛ : Λ ≤ Λ') (hΓ : s8FaceBonding R γ₀ Λ Γ) : s8FaceBonding R γ₀ Λ' Γ := by
  intro i
  obtain ⟨h1, h2, h3, h4⟩ := hΓ i
  refine ⟨fun t ht => ⟨(h1 t ht).1, (h1 t ht).2.trans hΛ⟩, h2, fun t ht => (h3 t ht).trans hΛ,
    fun t ht t' ht' => (h4 t ht t' ht').trans
      (mul_le_mul_of_nonneg_right hΛ (norm_nonneg _))⟩

/-- Start of the iteration: the initial gradient bound, `|∇V| ≤ Kg K q^{-1/2}`. -/
theorem s8critvs_start (hGS : s8_grad_start_statement) (hD27 : section3_dong27_laminate_statement)
    (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hc₁ : 0 < c₁) (hθ : 0 < θ) (hθ1 : θ < 1) (hM : ∀ i, 0 ≤ M i)
    (γ₀ γbar : ℝ) (β : ℝ≥0) (C₆ K : ℝ) (hγ₀ : 0 < γ₀) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧
      s8critvs_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ₀ γbar β C₆ K C (-(1 / 2 : ℝ)) := by
  have hM0 := hM 0
  have hM1 := hM 1
  have hc₂ : (0 : ℝ) < 1 + M 0 + M 1 := by linarith
  obtain ⟨Kg, hKg, hS⟩ := hGS hD27 n hn γ₀ K R₀ c₁ (1 + M 0 + M 1) θ hR₀ hγ₀ hc₁ hc₂ hθ hθ1
  refine ⟨Kg * K, mul_nonneg (by linarith) hK, ?_⟩
  intro ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW Γ g w V hbond hsol hV hVw hVbd
    hg0 hgθ _hglip _hpkg j _heven _hodd
  exact hS ε hε hεR4 hεR16 a Q (fun i => (h i).val) hgeom W hb hl hW Γ g w V K hK hbond hsol hV hVw
    hVbd hg0 hgθ

end PaperFormalization.Internal

end
