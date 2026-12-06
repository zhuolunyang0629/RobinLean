module

public import PaperFormalization.Internal.Section8IterVGStep
public import PaperFormalization.Internal.Section5MainStepGenArith
public import PaperFormalization.Internal.Section5MainIterGenArith
public import PaperFormalization.Internal.Section5NonresonantMesh

/-! # The general iteration (Section 8): `A52.s8_iteration_general_of_nodes_statement`

Mesh `section5_nonresonant_mesh (a := min(α₀,1)) (σ := min(σ,β))`; start the initial gradient bound at `q^{−1/2}`, steps `j = 0, …, N`
(the weighted general step + the abstract general step over the centre-gradient estimate and the vertical bound) at `(σ', s) = (τ, 1/2 − jτ/2)`; mode disjunction: for `μγ̄ = 1`
(`n ≥ 3`, `α₀ < 1`) the first-order clause `τ ≤ 2 s_j`, for `μγ̄ ≠ 1` the first-order clause at `j = 0`
and the corrected clause (`s_j < 1/2`, `τ ≤ β + 2 s_j`) for `j ≥ 1`. Copy of
`section5_main_iteration_general_of_step` over `s8iterg_step`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5 PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- The general iteration from the weighted general step, the abstract general step, the centre-gradient estimate, the initial gradient bound, the vertical bound. -/
theorem section8_iteration_general_of_nodes : A52.s8_iteration_general_of_nodes_statement := by
  intro hSW hAS hS3C hGS hA2 hT51 hD27 hGT n hn hn3 μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hk₀ hθ hθ1 hM
    γ₀ γbar β C₆ K hγ₀ hγbar hβ hC₆ hK
  obtain ⟨α₀, hα⟩ : ∃ α₀ : ℝ, α₀ = (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γbar))) / 2 := ⟨_, rfl⟩
  have hα0 : 0 < α₀ := by
    rw [hα]; exact section5_stepgen_alpha0_pos (by exact_mod_cast hn) (mul_pos hμ hγbar)
  have ha0 : 0 < min α₀ 1 := lt_min hα0 one_pos
  have hσβ : (0 : ℝ) < min (σ : ℝ) (β : ℝ) := lt_min (by exact_mod_cast hσ) (by exact_mod_cast hβ)
  obtain ⟨τ, δ, N, hτ0, hτσβ, hδ0, hNa, haN, hmesh, hgap⟩ :=
    section5_nonresonant_mesh (min α₀ 1) _ ha0 (min_le_right _ _) hσβ
  have hτσ : τ ≤ (σ : ℝ) := hτσβ.trans (min_le_left _ _)
  have hτβ : τ ≤ (β : ℝ) := hτσβ.trans (min_le_right _ _)
  have hσ1' : (σ : ℝ) < 1 := by exact_mod_cast hσ1
  obtain ⟨K₀, hK₀, hB0⟩ := s8iterg_start hGS hD27 n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hθ hθ1 hM
    γ₀ γbar β C₆ K hγ₀ hK
  have h0 : s8iterg_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ₀ γbar β C₆ K K₀
      (-((1 / 2 : ℝ) - ((0 : ℕ) : ℝ) * τ / 2)) := by
    have e0 : -((1 / 2 : ℝ) - ((0 : ℕ) : ℝ) * τ / 2) = -(1 / 2 : ℝ) := by norm_num
    rw [e0]
    exact hB0
  have hst : ∀ j : ℕ, j ≤ N → ∀ K' : ℝ, K₀ ≤ K' →
      s8iterg_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ₀ γbar β C₆ K K'
        (-((1 / 2 : ℝ) - (j : ℝ) * τ / 2)) →
      ∃ C : ℝ, 0 < C ∧ s8iterg_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ₀ γbar β C₆ K C
        ((min (min α₀ 1) (1 + τ - 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2)) - 1) / 2) := by
    intro j hj K' _ hB'
    obtain ⟨hs0, hs1, hδj⟩ := hmesh j hj
    have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj
    have hjτ : (j : ℝ) * τ ≤ (N : ℝ) * τ := mul_le_mul_of_nonneg_right hjN hτ0.le
    have hres : τ ≤ 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2) ∨ (μ * γbar ≠ 1 ∧
        (1 / 2 : ℝ) - (j : ℝ) * τ / 2 < 1 / 2 ∧
        τ ≤ (β : ℝ) + 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2)) := by
      by_cases hμγ : μ * γbar = 1
      · left
        have hlt : α₀ < 1 := by
          rw [hα]; exact section5_iterg_alpha0_lt_one (by exact_mod_cast hn3) hμγ
        have ha1 : min α₀ 1 < 1 := (min_le_left _ _).trans_lt hlt
        have hτa := hgap ha1
        linarith
      · rcases Nat.eq_zero_or_pos j with h0 | hpos
        · left
          subst h0
          simp only [Nat.cast_zero]
          linarith
        · right
          have hjpos : (1 : ℝ) ≤ j := by exact_mod_cast hpos
          have : (1 : ℝ) * τ ≤ (j : ℝ) * τ := mul_le_mul_of_nonneg_right hjpos hτ0.le
          refine ⟨hμγ, by linarith, by linarith⟩
    have hδp : δ ≤ |1 + τ - 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2) - min α₀ 1| := hδj
    exact s8iterg_step hSW hAS hS3C hA2 hT51 hD27 hGT n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hθ hθ1
      hM γ₀ γbar β C₆ K hγ₀ hγbar hβ hC₆ hK τ ((1 / 2 : ℝ) - (j : ℝ) * τ / 2) δ hτ0 hτσ hs0 hs1 hδ0
      hres α₀ hα hδp K' hB'
  obtain ⟨C, hC, hB⟩ := section5_iterg_induction
    (fun K' e => s8iterg_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ₀ γbar β C₆ K K' e) K₀ N
    (fun j : ℕ => -((1 / 2 : ℝ) - (j : ℝ) * τ / 2))
    (fun j : ℕ => (min (min α₀ 1) (1 + τ - 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2)) - 1) / 2)
    ((min α₀ 1 - 1) / 2)
    (fun _ _ _ hKK hB' => s8iterg_bound_mono hKK hB') h0 hst
    (fun j hj => section5_iterg_exp_step hτ0 hNa hj) (section5_iterg_exp_last haN)
  refine ⟨C, hC, ?_⟩
  intro ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW Γ g w V hbond hsol hV hVw hVbd hg0
    hgθ hglip κ₂ hκ0 hκK hpkg
  rw [hα] at hB
  exact hB ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW Γ g w V hbond hsol hV hVw hVbd
    hg0 hgθ hglip κ₂ hκ0 hκK hpkg

end PaperFormalization.Internal

end
