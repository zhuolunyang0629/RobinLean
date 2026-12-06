module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section5QuadraticGap
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5UHStatementsA4s
public import PaperFormalization.Internal.Section5UHStatementsA2
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import PaperFormalization.Internal.Section5MainStatements3
public import PaperFormalization.Internal.Section5MainStatements6
public import PaperFormalization.Internal.Section5UHThinGeneralStart
public import PaperFormalization.Internal.Section5UHVertical
public import PaperFormalization.Internal.Section5MainStepGenArith
public import PaperFormalization.Internal.Section5MainIterGenArith
public import PaperFormalization.Internal.Section5MainCritArith
public import PaperFormalization.Internal.Section6MainArith
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Theorem 1.4, critical case (`n = 2`, `μγ = 1`): the general iteration to `q^{−τ/2}`

`τ = 1/(N+2)` with `2τ ≤ σ`; `N + 1` general iteration steps at `(σ', s) = (τ, 1/2 − kτ/2)`, `k = 0, …, N`
(`p_k = (k+1)τ ≤ 1 − τ`, gap `δ₀ = τ` to `min(α₀, 1) = 1`, critical premise `τ ≤ 2 s_k`), started at
`|∇V| ≤ Kg K q^{−1/2}` (the Section 3 first estimate) with the vertical derivative bound (GT 8.11) at every step,
end at `|∇V| ≤ K_N q^{−τ/2}`. Same scheme as the general iteration (`section5_iterg_induction`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

/-- The gradient bound `|∇V| ≤ C q^e` on `Ω_{R₀/2}` for all thin data (the binder list of
`main_iteration_general_statement` after `∃ C`, without symmetry). -/
def section6_crit2_bound (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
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
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
    ‖fderiv ℝ V x‖ ≤ C * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ e

/-- `N + 1` general iteration steps at `n = 2`, `μγ = 1`: `|∇V| ≤ K_N q^{−τ/2}` with `0 < 2τ ≤ σ`. -/
theorem section6_crit2_iter (hSG : main_step_general_statement)
    (hT51 : section5_reduced_decay_statement) (hS3 : section3_local_estimates_statement)
    (hGT : Internal.section5_a01_gt811_smooth_statement)
    (n : ℕ) (hn : 2 ≤ n) (hn₂ : n = 2) (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hc₁ : 0 < c₁) (hk₀ : 0 < k₀) (hθ : 0 < θ) (hθ1 : θ < 1) (hM : ∀ i, 0 ≤ M i)
    (γ : ℝ) (hγ : 0 < γ) (β : ℝ≥0) (C₆ K : ℝ) (hβ : 0 < β) (hC₆ : 0 ≤ C₆) (hK : 0 ≤ K)
    (hμγ : μ * γ = 1) :
    ∃ τ KN : ℝ, 0 < τ ∧ 2 * τ ≤ (σ : ℝ) ∧ τ ≤ 1 ∧ 0 ≤ KN ∧
      section6_crit2_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ hγ β C₆ K KN (-(τ / 2)) := by
  have hM0 := hM 0
  have hM1 := hM 1
  have hc₂ : (0 : ℝ) < 1 + M 0 + M 1 := by linarith
  -- the initial bound `q^{-1/2}` (first Section 3 estimate) and the vertical derivative bound (GT 8.11)
  have hstx := section5_tg_grad_start hS3 n hn γ R₀ c₁ (1 + M 0 + M 1) θ hR₀ hγ hc₁ hc₂ hθ hθ1
  obtain ⟨Kg, hKg1, hKgγ⟩ := hstx
  have hstx2 := hKgγ γ le_rfl
  obtain ⟨C₂s, -, hst⟩ := hstx2
  have hA2x := section5_vertical_derivative_bound hS3 hGT n hn θ hθ hθ1 γ R₀ c₁ (1 + M 0 + M 1)
    hγ hR₀ hc₁ hc₂
  obtain ⟨CA, -, hA2⟩ := hA2x
  have hK₀x : ∃ K₀ : ℝ, K₀ = max K (max (Kg * K) (CA * K)) := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ := hK₀x
  have hKK₀ : K ≤ K₀ := by rw [hK₀]; exact le_max_left _ _
  have hKgK₀ : Kg * K ≤ K₀ := by rw [hK₀]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hCAK₀ : CA * K ≤ K₀ := by rw [hK₀]; exact (le_max_right _ _).trans (le_max_right _ _)
  -- the mesh `τ = 1/(N+2)`, `2τ ≤ σ`
  have hσ0 : (0 : ℝ) < σ := by exact_mod_cast hσ
  obtain ⟨N, τ, hτ0, hNτ, hτσ2, hτ1⟩ := section6_crit2_mesh hσ0
  have hτσ : τ ≤ (σ : ℝ) := by linarith
  -- `α₀ = 1` at `n = 2`, `μγ = 1`
  set α₀ := (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γ))) / 2 with hα₀
  have hα1 : α₀ = 1 := by
    rw [hα₀, section6_alpha0_eq_alpha_of_two hn₂ (μ * γ)]
    exact section5_crit_alpha_eq_one (by exact_mod_cast hn) hμγ
  have ha1 : min α₀ 1 = 1 := by rw [hα1, min_self]
  have hlast := section6_crit2_last hτ0 hNτ
  have hN1a : ((N + 1 : ℕ) : ℝ) * τ < min α₀ 1 := by rw [ha1]; exact hlast.1
  -- monotonicity in the constant
  have hmono : ∀ K₁ K₂ e, K₁ ≤ K₂ →
      section6_crit2_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ hγ β C₆ K K₁ e →
      section6_crit2_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ hγ β C₆ K K₂ e := by
    intro K₁ K₂ e hK12 hB ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW g w V hsol hV
      hVw hVbd hg0 hgθ hglip hpkg x hx
    have h1 := hB ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW g w V hsol hV hVw hVbd
      hg0 hgθ hglip hpkg x hx
    have hq : 0 ≤ (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ e := Real.rpow_nonneg (by positivity) _
    exact h1.trans (mul_le_mul_of_nonneg_right hK12 hq)
  -- the initial bound (first Section 3 estimate)
  have h0 : section6_crit2_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ hγ β C₆ K K₀
      (-((1 / 2 : ℝ) - ((0 : ℕ) : ℝ) * τ / 2)) := by
    intro ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW g w V hsol hV hVw hVbd hg0 hgθ
      hglip hpkg x hx
    have hs := hst ε hε hεR4 hεR16 a Q (fun i => (h i).val) hgeom W hb hl hW g w V K hK hsol hV
      hVw hVbd hg0 hgθ
    have h1 := hs.1 x hx
    have e0 : -((1 / 2 : ℝ) - ((0 : ℕ) : ℝ) * τ / 2) = -(1 / 2 : ℝ) := by norm_num
    rw [e0]
    have hq : 0 ≤ (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    exact h1.trans (mul_le_mul_of_nonneg_right hKgK₀ hq)
  -- one general iteration step at `(σ', s) = (τ, 1/2 − jτ/2)`, `j ≤ N`
  have hstep : ∀ j, j ≤ N → ∀ K', K₀ ≤ K' →
      section6_crit2_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ hγ β C₆ K K'
        (-((1 / 2 : ℝ) - (j : ℝ) * τ / 2)) →
      ∃ C, 0 < C ∧ section6_crit2_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ hγ β C₆ K C
        ((min (min α₀ 1) (1 + τ - 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2)) - 1) / 2) := by
    intro j hj K' hK' hB
    have hKK' : K ≤ K' := hKK₀.trans hK'
    have hK'0 : 0 ≤ K' := hK.trans hKK'
    obtain ⟨hs0, hs1, hres2', hδ'⟩ := section6_crit2_step_arith hτ0 hNτ hj
    have hres1 : μ * γ ≠ 1 → τ ≤ (β : ℝ) + 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2) :=
      fun h' => absurd hμγ h'
    have hres2 : μ * γ = 1 → τ ≤ 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2) := fun _ => hres2'
    have hδj : τ ≤ |1 + τ - 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2) - min α₀ 1| := by
      rw [ha1]; exact hδ'
    have hSx := hSG hT51 hS3 n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hk₀ hθ hθ1 hM γ hγ β C₆ K' hβ
      hC₆ hK'0 τ ((1 / 2 : ℝ) - (j : ℝ) * τ / 2) τ hτ0 hτσ hs0 hs1 hτ0 hres1 hres2 hδj
    obtain ⟨C, hC, hCb⟩ := hSx
    refine ⟨C, hC, ?_⟩
    intro ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW g w V hsol hV hVw hVbd hg0 hgθ
      hglip hpkg
    have hvn := hA2 γ le_rfl ε hε hεR4 hεR16 a Q (fun i => (h i).val) hgeom W hb hl hW g w V K hK
      hsol hV hVw hVbd hg0 hgθ
    exact hCb ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW g w V hsol hV hVw
      (fun x hx => (hVbd x hx).trans hKK') hg0
      (fun i => (hgθ i).trans (ENNReal.ofReal_le_ofReal hKK'))
      (fun i t ht t' ht' => (hglip i t ht t' ht').trans
        (mul_le_mul_of_nonneg_right hKK' (norm_nonneg _)))
      hpkg (fun x hx => (hvn x hx).trans (hCAK₀.trans hK'))
      (hB ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW g w V hsol hV hVw hVbd hg0 hgθ
        hglip hpkg)
  -- exponents: below `N` the next mesh exponent, at `N` the exponent `−τ/2`
  have hf : ∀ j, j < N →
      (min (min α₀ 1) (1 + τ - 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2)) - 1) / 2 =
        -((1 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ) * τ / 2) :=
    fun j hj => section5_iterg_exp_step (a := min α₀ 1) (N := N + 1) (j := j) hτ0 hN1a (by omega)
  have hfN : (min (min α₀ 1) (1 + τ - 2 * ((1 / 2 : ℝ) - (N : ℝ) * τ / 2)) - 1) / 2 = -(τ / 2) := by
    rw [section5_iterg_exp_step (a := min α₀ 1) (N := N + 1) (j := N) hτ0 hN1a (by omega), hlast.2]
  have hind := section5_iterg_induction
    (fun K' e => section6_crit2_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ hγ β C₆ K K' e) K₀ N
    (fun j => -((1 / 2 : ℝ) - (j : ℝ) * τ / 2))
    (fun j => (min (min α₀ 1) (1 + τ - 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2)) - 1) / 2)
    (-(τ / 2)) hmono h0 hstep hf hfN
  obtain ⟨KN, hKN, hBN⟩ := hind
  exact ⟨τ, KN, hτ0, hτσ2, hτ1, hKN.le, hBN⟩

end PaperFormalization.Internal

end
