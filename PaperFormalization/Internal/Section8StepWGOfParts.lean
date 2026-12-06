module

public import PaperFormalization.Internal.Section8StatementsIter
public import PaperFormalization.Internal.Section8StepWGCore
public import PaperFormalization.Internal.Section8StepWGCorr

/-! # STEPW-G (Section 8): composition

`A52.s8_weighted_general_statement` from the two analytic sub-contracts S1 (linear corrector) and
S2 (fibre path bound): mode (i) `σ' ≤ 2s` with `ℓ = 0` (`section8_stepwg_rem_first`), mode (ii)
`μγ̄ ≠ 1, s < 1/2, σ' ≤ β + 2s` with the corrector `ℓ = ⟨p, ·⟩` (`section8_stepwg_rem_corr`), both
through the ε-level core `section8_stepwg_core`. Constants: `X = C C₆ (K + 1) + A` with `C` from
STEP-W's `section5_stepw_const_exists`, `A` per mode; `L₀ = 0` resp.
`|2μ − 2/γ̄|⁻¹ K (2K/γ₀²)`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section5 PaperFormalization.Internal.A52

theorem section8_weighted_general_of_parts (hS1 : section8_stepwg_linear_corrector_statement)
    (hS2 : section8_stepwg_fibre_path_statement) : s8_weighted_general_statement := by
  intro n hn μ R₀ c₁ σ M hμ hR₀ hσ hσ1 hc₁ hM γ₀ γbar β C₆ K hγ₀ _hβ hC₆ hK σ' s hσ'0 hσ'σ hs0
    hs1 hmode
  obtain ⟨Aq, hAq, hAqp⟩ := section5_quadratic_remainder_uniform (n - 1) R₀ μ hR₀ hμ σ hσ hσ1 M hM
  obtain ⟨C, Cδ, Λ, hC, hCδd, hΛd, hCF, hCG⟩ :=
    section5_stepw_const_exists μ R₀ Aq (σ : ℝ) σ' s M hμ hR₀ hAq hM
  have hσ1r : (σ : ℝ) < 1 := by exact_mod_cast hσ1
  have hσ'1 : σ' ≤ 1 := by linarith
  have hX0 : 0 ≤ C * C₆ * (K + 1) := mul_nonneg (mul_nonneg hC.le hC₆) (by linarith)
  have hμi : 0 ≤ μ⁻¹ := inv_nonneg.2 hμ.le
  have hKg : 0 ≤ 2 * K / γ₀ ^ 2 := div_nonneg (by linarith) (by positivity)
  have hrp : ∀ e : ℝ, 0 ≤ R₀ ^ e := fun e => Real.rpow_nonneg hR₀.le e
  rcases hmode with hm | ⟨hμγ, hs2, hσβ⟩
  · -- mode (i): first order, no shift
    have hA₁ : 0 ≤ μ⁻¹ * (C₆ * R₀ ^ ((1 + (β : ℝ)) - (1 + σ' - 2 * s)) +
        K * R₀ ^ ((1 : ℝ) - (1 + σ' - 2 * s)) +
        2 * K / γ₀ ^ 2 * K * R₀ ^ ((1 : ℝ) - (1 + σ' - 2 * s))) :=
      mul_nonneg hμi (add_nonneg (add_nonneg (mul_nonneg hC₆ (hrp _)) (mul_nonneg hK (hrp _)))
        (mul_nonneg (mul_nonneg hKg hK) (hrp _)))
    refine ⟨C * C₆ * (K + 1) + μ⁻¹ * (C₆ * R₀ ^ ((1 + (β : ℝ)) - (1 + σ' - 2 * s)) +
        K * R₀ ^ ((1 : ℝ) - (1 + σ' - 2 * s)) +
        2 * K / γ₀ ^ 2 * K * R₀ ^ ((1 : ℝ) - (1 + σ' - 2 * s))), 0, add_nonneg hX0 hA₁,
      le_rfl, ?_⟩
    intro ε hε _hεR h hgeom hnorm hgap a Q W hW w V Γ hB hVC hVw hVbd hgrad κ₂ _hκ0 hκK hpkg
    have hδ : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
        0 ≤ (h 0).val t - (h 1).val t := fun t ht =>
      le_trans (mul_nonneg hc₁.le (sq_nonneg _)) (hgeom.2.1 t ht)
    have hVbd' : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀,
        |V x| ≤ K := fun x hx => hVbd x (by rw [hW]; exact hx)
    refine ⟨fun t => inner ℝ (0 : EuclideanSpace ℝ (Fin (n - 1))) t, fun t => by simp, ?_⟩
    exact section8_stepwg_core hS1 hn hμ hR₀ hc₁ hM hC₆ hK hσ'0 hσ'σ hσ1r hs0 hs1 hAq hCδd hΛd
      hCF hCG hε h hgeom hnorm (fun t ht => (hAqp h hnorm hgap t ht).1) a Q W hW w V Γ hVC hVw
      hVbd hgrad hpkg 0 _ hA₁
      (section8_stepwg_rem_first hμ hR₀ hγ₀ hC₆ hK hκK hσ'0 hm hs1 hε (fun i => (h i).val) hδ
        a Q V hVbd' Γ hB)
  · -- mode (ii): the corrector
    have hΛh : 0 ≤ M 0 + M 1 := by linarith [hM 0, hM 1]
    have hA₂ : 0 ≤ μ⁻¹ * (C₆ * R₀ ^ ((1 + (β : ℝ)) - (1 + σ' - 2 * s)) +
        2 * (K / γ₀ ^ 2 + K * K / γ₀ ^ 3) * K * R₀ ^ ((2 : ℝ) - (1 + σ' - 2 * s)) +
        2 * K / γ₀ ^ 2 * ((1 + (M 0 + M 1)) / (1 - 2 * s) * K) *
          R₀ ^ ((2 - 2 * s) - (1 + σ' - 2 * s))) := by
      have h1 : 0 ≤ K / γ₀ ^ 2 := div_nonneg hK (by positivity)
      have h2 : 0 ≤ K * K / γ₀ ^ 3 := div_nonneg (mul_nonneg hK hK) (by positivity)
      have h3 : 0 ≤ (1 + (M 0 + M 1)) / (1 - 2 * s) := div_nonneg (by linarith) (by linarith)
      exact mul_nonneg hμi (add_nonneg (add_nonneg (mul_nonneg hC₆ (hrp _))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg h1 h2)) hK) (hrp _)))
        (mul_nonneg (mul_nonneg hKg (mul_nonneg h3 hK)) (hrp _)))
    refine ⟨C * C₆ * (K + 1) + μ⁻¹ * (C₆ * R₀ ^ ((1 + (β : ℝ)) - (1 + σ' - 2 * s)) +
        2 * (K / γ₀ ^ 2 + K * K / γ₀ ^ 3) * K * R₀ ^ ((2 : ℝ) - (1 + σ' - 2 * s)) +
        2 * K / γ₀ ^ 2 * ((1 + (M 0 + M 1)) / (1 - 2 * s) * K) *
          R₀ ^ ((2 - 2 * s) - (1 + σ' - 2 * s))),
      |(2 * μ - 2 * γbar⁻¹)⁻¹| * K * (2 * K / γ₀ ^ 2), add_nonneg hX0 hA₂,
      mul_nonneg (mul_nonneg (abs_nonneg _) hK) hKg, ?_⟩
    intro ε hε _hεR h hgeom hnorm hgap a Q W hW w V Γ hB hVC hVw hVbd hgrad κ₂ _hκ0 _hκK hpkg
    have hδ : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
        0 ≤ (h 0).val t - (h 1).val t := fun t ht =>
      le_trans (mul_nonneg hc₁.le (sq_nonneg _)) (hgeom.2.1 t ht)
    have hVbd' : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀,
        |V x| ≤ K := fun x hx => hVbd x (by rw [hW]; exact hx)
    have hMi : ∀ i, M i ≤ M 0 + M 1 := fun i =>
      match i with
      | 0 => le_add_of_nonneg_right (hM 1)
      | 1 => le_add_of_nonneg_left (hM 0)
    have hdh : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
        ‖fderiv ℝ (h i).val t‖ ≤ M 0 + M 1 := fun i t ht =>
      (section4_c2_graph_deriv_norm_bounds σ (h i) (M i) (hM i) (hnorm i) (hgeom.1 i).2.1 ht).2.trans
        (hMi i)
    have hVd : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
        DifferentiableAt ℝ V x := by
      intro x hx
      have hxW : x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [hW]
        exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, by linarith [hx.2.2.2.2]⟩
      exact (hVC.differentiableOn one_ne_zero).differentiableAt (W.isOpen.mem_nhds hxW)
    obtain ⟨p, hp, hrem⟩ := section8_stepwg_rem_corr (κ₂ := κ₂) hS2 hμ hR₀ hγ₀ hC₆ hK hΛh hσ'0
      hσ'1 hσβ hs0 hs2 hε hμγ h hdh hδ a Q V hVd hgrad hVbd' Γ hB
    refine ⟨fun t => inner ℝ p t, fun t => ?_, ?_⟩
    · exact (abs_real_inner_le_norm p t).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    · exact section8_stepwg_core hS1 hn hμ hR₀ hc₁ hM hC₆ hK hσ'0 hσ'σ hσ1r hs0 hs1 hAq hCδd hΛd
        hCF hCG hε h hgeom hnorm (fun t ht => (hAqp h hnorm hgap t ht).1) a Q W hW w V Γ hVC hVw
        hVbd hgrad hpkg p _ hA₂ hrem

end PaperFormalization.Internal

end
