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
public import PaperFormalization.Internal.Section6MainStatements2
public import PaperFormalization.Internal.Section5UHThinGeneralStart
public import PaperFormalization.Internal.Section5UHVertical
public import PaperFormalization.Internal.Section5NonresonantMesh
public import PaperFormalization.Internal.Section5MainStepGenArith
public import PaperFormalization.Internal.Section5MainIterGenArith
public import PaperFormalization.Internal.Section5MainStepGen
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Iteration for Theorem 1.4 (thin core, `3 ≤ n ∨ μγ ≠ 1`), from the general step

Adaptation of `section5_main_iteration_general_of_step` (`Section5MainIterGenCore`): initial
bound `|∇V| ≤ Kg K q^{-1/2}` (first Section 3 estimate, `section5_tg_grad_start`), vertical derivative `|∂ₙV| ≤ C K`
on `Ω_{3R₀/8}` (`section5_vertical_derivative_bound`, GT 8.11), the nonresonant mesh
`section5_nonresonant_mesh (a := min(α₀,1)) (σ := min(σ,β))`, then the general step at `(σ', s) = (τ, 1/2 − kτ/2)`.
The only change: the general step's critical premise `μγ = 1 → τ ≤ 2 s_k` is obtained from `3 ≤ n` (then `α₀ < 1`
and the mesh property `τ < 1 − a`) or is vacuous (`μγ ≠ 1`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

/-- Iteration for Theorem 1.4 from the general step. -/
theorem section6_main_iteration_general2_of_step (hSG : main_step_general_statement) :
    main_iteration_general2_statement := by
  intro hT51 hS3 hGT n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hk₀ hθ hθ1 hM γ hγ β C₆ K hβ
    hC₆ hK hn3
  have hM0 := hM 0
  have hM1 := hM 1
  have hc₂ : (0 : ℝ) < 1 + M 0 + M 1 := by linarith
  -- the initial bound `q^{-1/2}` (first Section 3 estimate) and the vertical derivative
  have hstx := section5_tg_grad_start hS3 n hn γ R₀ c₁ (1 + M 0 + M 1) θ hR₀ hγ hc₁ hc₂ hθ hθ1
  obtain ⟨Kg, -, hKgγ⟩ := hstx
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
  -- the exponent `a = min(α₀, 1)` and the nonresonant mesh
  set α₀ := (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γ))) / 2 with hα₀
  have hα0 : 0 < α₀ := section5_stepgen_alpha0_pos (by exact_mod_cast hn) (mul_pos hμ hγ)
  have ha0 : 0 < min α₀ 1 := lt_min hα0 one_pos
  have hσβ : (0 : ℝ) < min (σ : ℝ) (β : ℝ) := lt_min (by exact_mod_cast hσ) (by exact_mod_cast hβ)
  have hmx := section5_nonresonant_mesh (min α₀ 1) _ ha0 (min_le_right _ _) hσβ
  obtain ⟨τ, δ, N, hτ0, hτσβ, hδ0, hNa, haN, hmesh, hgap⟩ := hmx
  have hτσ : τ ≤ (σ : ℝ) := hτσβ.trans (min_le_left _ _)
  have hτβ : τ ≤ (β : ℝ) := hτσβ.trans (min_le_right _ _)
  refine section5_iterg_induction (fun K' e => ∀ (ε : ℝ) (hε : 0 < ε), ε < R₀ / 4 →
      ε ≤ R₀ ^ 2 / 16 → ∀ (k : Fin 2 → ℝ), (∀ i, k₀ ≤ k i) →
      ∀ (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀),
      Section3.section3_graph_geometry R₀ c₁ (1 + M 0 + M 1) (fun i => (h i).val) →
      (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
      section5_quadratic_gap hR₀ μ hμ σ hσ hσ1 h →
      ∀ (a : EuclideanSpace ℝ (Fin n))
        (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
        (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
        (hl : Geometry.has_lipschitz_boundary W),
      (W : Set (EuclideanSpace ℝ (Fin n))) =
        Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ →
      ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (w : ↥(Sobolev.h1_subspace W))
        (V : EuclideanSpace ℝ (Fin n) → ℝ),
      Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R₀ γ (fun i => (h i).val) g w →
      ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
      V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
      (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
      (∀ i, g i 0 = 0) →
      (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R₀) (g i) ≤ ENNReal.ofReal K) →
      (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
        ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
          |g i t - g i t'| ≤ K * ‖t - t'‖) →
      l56_package n hn R₀ μ γ ε β C₆ hμ hγ hε a Q h W w k →
      ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
        ‖fderiv ℝ V x‖ ≤ K' * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ e) K₀ N
    (fun j => -((1 / 2 : ℝ) - (j : ℝ) * τ / 2))
    (fun j => (min (min α₀ 1) (1 + τ - 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2)) - 1) / 2)
    ((min α₀ 1 - 1) / 2) ?_ ?_ ?_ ?_ ?_
  · -- monotonicity in the constant
    intro K₁ K₂ e hK12 hB ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW g w V hsol hV
      hVw hVbd hg0 hgθ hglip hpkg x hx
    have h1 := hB ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW g w V hsol hV hVw hVbd
      hg0 hgθ hglip hpkg x hx
    have hq : 0 ≤ (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ e := Real.rpow_nonneg (by positivity) _
    exact h1.trans (mul_le_mul_of_nonneg_right hK12 hq)
  · -- the initial bound (first Section 3 estimate)
    intro ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW g w V hsol hV hVw hVbd hg0 hgθ
      hglip hpkg x hx
    have hs := hst ε hε hεR4 hεR16 a Q (fun i => (h i).val) hgeom W hb hl hW g w V K hK hsol hV
      hVw hVbd hg0 hgθ
    have h1 := hs.1 x hx
    have e0 : -((1 / 2 : ℝ) - ((0 : ℕ) : ℝ) * τ / 2) = -(1 / 2 : ℝ) := by norm_num
    show ‖fderiv ℝ V x‖ ≤ K₀ * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-((1 / 2 : ℝ) - ((0 : ℕ) : ℝ) * τ / 2))
    rw [e0]
    have hq : 0 ≤ (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    exact h1.trans (mul_le_mul_of_nonneg_right hKgK₀ hq)
  · -- one general step at `(σ', s) = (τ, 1/2 − jτ/2)`
    intro j hj K' hK' hB
    have hmj := hmesh j hj
    obtain ⟨hs0, hs1, hδj⟩ := hmj
    have hKK' : K ≤ K' := hKK₀.trans hK'
    have hK'0 : 0 ≤ K' := hK.trans hKK'
    have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj
    have hjτ : (j : ℝ) * τ ≤ (N : ℝ) * τ := mul_le_mul_of_nonneg_right hjN hτ0.le
    have hres1 : μ * γ ≠ 1 → τ ≤ (β : ℝ) + 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2) := fun _ => by
      linarith
    have hres2 : μ * γ = 1 → τ ≤ 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2) := fun hμγ => by
      have hlt : α₀ < 1 := by
        rcases hn3 with hn3 | hne
        · rw [hα₀]; exact section5_iterg_alpha0_lt_one (by exact_mod_cast hn3) hμγ
        · exact absurd hμγ hne
      have ha1 : min α₀ 1 < 1 := (min_le_left _ _).trans_lt hlt
      have hτa := hgap ha1
      linarith
    have hSx := hSG hT51 hS3 n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hk₀ hθ hθ1 hM γ hγ β C₆ K' hβ
      hC₆ hK'0 τ ((1 / 2 : ℝ) - (j : ℝ) * τ / 2) δ hτ0 hτσ hs0 hs1 hδ0 hres1 hres2 hδj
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
  · -- exponents below the crossing
    intro j hj
    exact section5_iterg_exp_step hτ0 hNa hj
  · -- the last exponent
    exact section5_iterg_exp_last haN

/-- Iteration for Theorem 1.4 (thin core): the general step is proved (`section5_main_step_general`). -/
theorem section6_main_iteration_general2 : main_iteration_general2_statement :=
  section6_main_iteration_general2_of_step section5_main_step_general

end PaperFormalization.Internal

end
