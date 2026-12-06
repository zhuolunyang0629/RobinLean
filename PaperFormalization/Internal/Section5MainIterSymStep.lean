module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3HolderNorm
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section5QuadraticGap
public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5UHStatementsA4s
public import PaperFormalization.Internal.Section5MainStatements3
public import PaperFormalization.Internal.Section5MainStatements6
public import PaperFormalization.Internal.Section5UHThinGeneralStart
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! # Theorem 1.1, symmetric iteration and critical case: the gradient-bound predicate, start and one step

`section5_iters_bound … C e` is the conclusion shape shared by the hypothesis and the conclusion of the symmetric step:
for all thin data of the symmetric Theorem 1.1 core, `|∇V| ≤ C q^e` on `Ω_{R₀/2}`. The start
(`q^{-1/2}`, `section5_tg_grad_start`) and one the symmetric step step (`main_step_symmetric_statement`
at the enlarged constant `max K K'`) are stated for it. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

/-- The gradient bound `|∇V| ≤ C q^e` on `Ω_{R₀/2}` for all thin symmetric data (the binder list of
`main_iteration_symmetric_statement` after `∃ C`). -/
def section5_iters_bound (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1) (γ : ℝ) (hγ : 0 < γ) (β : ℝ≥0)
    (C₆ K C e : ℝ) : Prop :=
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
    ‖fderiv ℝ V x‖ ≤ C * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ e

/-- Start of the iteration: `|∇V| ≤ Kg K q^{-1/2}` (first Section 3 estimate). -/
theorem section5_iters_start (hS3 : section3_local_estimates_statement)
    (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hc₁ : 0 < c₁) (hθ : 0 < θ) (hθ1 : θ < 1) (hM : ∀ i, 0 ≤ M i)
    (γ : ℝ) (hγ : 0 < γ) (β : ℝ≥0) (C₆ K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧
      section5_iters_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ hγ β C₆ K C (-(1 / 2 : ℝ)) := by
  have hM0 := hM 0
  have hM1 := hM 1
  have hc₂ : (0 : ℝ) < 1 + M 0 + M 1 := by linarith
  have hst := section5_tg_grad_start hS3 n hn γ R₀ c₁ (1 + M 0 + M 1) θ hR₀ hγ hc₁ hc₂ hθ hθ1
  obtain ⟨Kg, hKg, hKgγ⟩ := hst
  have hst2 := hKgγ γ le_rfl
  obtain ⟨C₂, -, hS⟩ := hst2
  refine ⟨Kg * K, mul_nonneg (by linarith) hK, ?_⟩
  intro ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW g w V hsol hV hVw hVbd hg0 hgθ
    _hglip _hpkg j _heven _hodd
  exact (hS ε hε hεR4 hεR16 a Q (fun i => (h i).val) hgeom W hb hl hW g w V K hK hsol hV hVw hVbd
    hg0 hgθ).1

/-- One the symmetric step step on the predicate: from `|∇V| ≤ K' q^{-s}` to `|∇V| ≤ C q^{(min(a,p)−1)/2}`. -/
theorem section5_iters_step (hSS : main_step_symmetric_statement)
    (hT51 : section5_reduced_decay_statement) (hS3 : section3_local_estimates_statement)
    (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hc₁ : 0 < c₁) (hk₀ : 0 < k₀) (hθ : 0 < θ) (hθ1 : θ < 1) (hM : ∀ i, 0 ≤ M i)
    (γ : ℝ) (hγ : 0 < γ) (β : ℝ≥0) (C₆ K : ℝ) (hβ : 0 < β) (hC₆ : 0 ≤ C₆) (hK : 0 ≤ K)
    (σ' s δ : ℝ) (hσ'0 : 0 < σ') (hσ'σ : σ' ≤ σ) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) (hδ : 0 < δ)
    (hres1 : μ * γ ≠ 1 → σ' ≤ (β : ℝ) + 2 * s) (hres2 : μ * γ = 1 → σ' ≤ 2 * s)
    (α : ℝ) (hα : α = (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ)))) / 2)
    (hδp : δ ≤ |1 + σ' - 2 * s - min α 1|) (K' : ℝ) (hK' : 0 ≤ K')
    (hB : section5_iters_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ hγ β C₆ K K' (-s)) :
    ∃ C : ℝ, 0 < C ∧ section5_iters_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ hγ β C₆ K C
      ((min (min α 1) (1 + σ' - 2 * s) - 1) / 2) := by
  subst hα
  have hKK : 0 ≤ max K K' := le_max_of_le_left hK
  have hst := hSS hT51 hS3 n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hk₀ hθ hθ1 hM γ hγ β C₆
    (max K K') hβ hC₆ hKK σ' s δ hσ'0 hσ'σ hs0 hs hδ hres1 hres2 hδp
  obtain ⟨C, hC, hCb⟩ := hst
  refine ⟨C, hC, ?_⟩
  intro ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW g w V hsol hV hVw hVbd hg0 hgθ
    hglip hpkg j heven hodd
  have hgr := hB ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW g w V hsol hV hVw hVbd
    hg0 hgθ hglip hpkg j heven hodd
  exact hCb ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW g w V hsol hV hVw
    (fun x hx => (hVbd x hx).trans (le_max_left _ _)) hg0
    (fun i => (hgθ i).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    (fun i t ht t' ht' => (hglip i t ht t' ht').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    hpkg j heven hodd
    (fun x hx => (hgr x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)))

end PaperFormalization.Internal

end
