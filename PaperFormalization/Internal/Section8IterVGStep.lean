module

public import PaperFormalization.Internal.Section8IterVGBound
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The general iteration (Section 8): one step on the predicate

the weighted general step (mode disjunction `σ' ≤ 2s ∨ (μγ̄ ≠ 1 ∧ s < 1/2 ∧ σ' ≤ β + 2s)`) and the abstract general step at the enlarged constant
`K'' = max (max K K') (CA K)` (`CA` from the vertical bound, so the vertical derivative is `≤ K''`), with the centre-gradient
constants `C₁, C₂` of the centre-gradient estimate at `Λ = K''`. Copy of `section5_main_iteration_general_of_step` (step part). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5 PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- One step: from `|∇V| ≤ K' q^{-s}` to `|∇V| ≤ C q^{(min(a,p)−1)/2}`, `a = min(α₀,1)`. -/
theorem s8iterg_step (hSW : s8_weighted_general_statement) (hAS : s8_step_general_statement)
    (hS3C : s8_centre_gradient_statement) (hA2 : s8_vertical_bound_statement)
    (hT51 : section5_reduced_decay_statement) (hD27 : section3_dong27_laminate_statement)
    (hGT : Internal.section5_a01_gt811_smooth_statement)
    (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hc₁ : 0 < c₁) (hθ : 0 < θ) (hθ1 : θ < 1) (hM : ∀ i, 0 ≤ M i)
    (γ₀ γbar : ℝ) (β : ℝ≥0) (C₆ K : ℝ) (hγ₀ : 0 < γ₀) (hγbar : 0 < γbar) (hβ : 0 < β)
    (hC₆ : 0 ≤ C₆) (hK : 0 ≤ K)
    (σ' s δ : ℝ) (hσ'0 : 0 < σ') (hσ'σ : σ' ≤ σ) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) (hδ : 0 < δ)
    (hres : σ' ≤ 2 * s ∨ (μ * γbar ≠ 1 ∧ s < 1 / 2 ∧ σ' ≤ (β : ℝ) + 2 * s))
    (α₀ : ℝ) (hα : α₀ = (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γbar))) / 2)
    (hδp : δ ≤ |1 + σ' - 2 * s - min α₀ 1|) (K' : ℝ)
    (hB : s8iterg_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ₀ γbar β C₆ K K' (-s)) :
    ∃ C : ℝ, 0 < C ∧ s8iterg_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ₀ γbar β C₆ K C
      ((min (min α₀ 1) (1 + σ' - 2 * s) - 1) / 2) := by
  subst hα
  have hσ'1 : σ' < 1 := lt_of_le_of_lt hσ'σ (by exact_mod_cast hσ1)
  have hM0 := hM 0
  have hM1 := hM 1
  have hc₂ : (0 : ℝ) < 1 + M 0 + M 1 := by linarith
  obtain ⟨CA, -, hA2'⟩ := hA2 hD27 hGT n hn θ hθ hθ1 γ₀ K R₀ c₁ (1 + M 0 + M 1) hγ₀ hR₀ hc₁ hc₂
  have hK1 : K ≤ max (max K K') (CA * K) := (le_max_left _ _).trans (le_max_left _ _)
  have hK2 : K' ≤ max (max K K') (CA * K) := (le_max_right _ _).trans (le_max_left _ _)
  have hK3 : CA * K ≤ max (max K K') (CA * K) := le_max_right _ _
  generalize hKK : max (max K K') (CA * K) = K'' at hK1 hK2 hK3
  have hK'' : 0 ≤ K'' := hK.trans hK1
  obtain ⟨C₁, C₂, -, -, hS3⟩ := hS3C hD27 n hn θ hθ hθ1 γ₀ K'' R₀ c₁ (1 + M 0 + M 1) hγ₀ hR₀ hc₁ hc₂
  obtain ⟨X, L₀, hX, hL₀, hW⟩ := hSW n hn μ R₀ c₁ σ M hμ hR₀ hσ hσ1 hc₁ hM γ₀ γbar β C₆ K'' hγ₀ hβ hC₆
    hK'' σ' s hσ'0 hσ'σ hs0 hs hres
  obtain ⟨C, hC, hCb⟩ := hAS hT51 n hn μ R₀ c₁ M hμ hR₀ hc₁ hM γbar K'' C₁ C₂ X L₀ hγbar hK'' hX hL₀
    σ' s δ hσ'0 hσ'1 hs0 hs hδ hδp
  refine ⟨C, hC, ?_⟩
  intro ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW' Γ g w V hbond hsol hV hVw hVbd hg0 hgθ
    hglip κ₂ hκ0 hκK hpkg
  have hbond' : s8FaceBonding R₀ γ₀ K'' Γ := s8iterg_bonding_mono hK1 hbond
  have hVbd' : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K'' := fun x hx => (hVbd x hx).trans hK1
  have hgθ' : ∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R₀) (g i) ≤ ENNReal.ofReal K'' :=
    fun i => (hgθ i).trans (ENNReal.ofReal_le_ofReal hK1)
  have hglip' : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, |g i t - g i t'| ≤ K'' * ‖t - t'‖ :=
    fun i t ht t' ht' => (hglip i t ht t' ht').trans (mul_le_mul_of_nonneg_right hK1 (norm_nonneg _))
  have hcg : s8CentreGradient n a Q ε R₀ (fun i => (h i).val) V K'' C₁ C₂ :=
    hS3 ε hε hεR4 hεR16 a Q (fun i => (h i).val) hgeom W hb hl hW' Γ g w V K'' hK'' hbond' hsol hV hVw
      hVbd' hg0 hgθ'
      (fun i t ht t' ht' => hglip' i t (Metric.ball_subset_ball (by linarith) ht)
        t' (Metric.ball_subset_ball (by linarith) ht'))
  have hvn := hA2' ε hε hεR4 hεR16 a Q (fun i => (h i).val) hgeom W hb hl hW' Γ g w V K hK hbond hsol
    hV hVw hVbd hg0 hgθ
  have hvn' : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (3 * R₀ / 8),
      |fderiv ℝ V x (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))| ≤ K'' :=
    fun x hx => (hvn x hx).trans hK3
  have hgr := hB ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW' Γ g w V hbond hsol hV hVw
    hVbd hg0 hgθ hglip κ₂ hκ0 hκK hpkg
  have hgr' : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
      ‖fderiv ℝ V x‖ ≤ K'' * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-s) := fun x hx =>
    (hgr x hx).trans (mul_le_mul_of_nonneg_right hK2 (Real.rpow_nonneg (by positivity) _))
  obtain ⟨ℓ, hℓ, hWI⟩ := hW ε hε hεR16 h hgeom hnorm hquad a Q W hW' w V Γ hbond' hV hVw hVbd' hgr'
    κ₂ hκ0 (hκK.trans hK1) hpkg
  rw [hW'] at hV hVbd'
  exact hCb ε hε hεR4 hεR16 (fun i => (h i).val) hgeom a Q V hV hVbd' hcg ℓ hℓ hWI hvn' hgr'

end PaperFormalization.Internal

end
