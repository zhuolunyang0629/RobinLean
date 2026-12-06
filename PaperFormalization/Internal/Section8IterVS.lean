module

public import PaperFormalization.Internal.Section8IterVSIter
public import PaperFormalization.Internal.Section5MainStepSymArith
public import PaperFormalization.Internal.Section5NonresonantMesh

/-! # The symmetric iteration (Section 8): `A52.s8_iteration_symmetric_of_nodes_statement`

`μγ̄ ≠ 1`. Mesh `section5_nonresonant_mesh (a := min(α,1)) (σ := min(σ,β))`; start the initial gradient bound, `N` steps
(the weighted symmetric step + the abstract symmetric step over the centre-gradient estimate) to `q^{−s_N}`, and a last step with `p_N = (N+1)τ > a` giving exponent
`(a − 1)/2`. Copy of `section5_main_iteration_symmetric_of_step` over `s8iter_step`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5 PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- The symmetric iteration from the weighted symmetric step, the abstract symmetric step, the centre-gradient estimate, the initial gradient bound. -/
theorem section8_iteration_symmetric_of_nodes : A52.s8_iteration_symmetric_of_nodes_statement := by
  intro hSW hAS hS3C hGS hT51 hD27 n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hk₀ hθ hθ1 hM γ₀ γbar β
    C₆ K hγ₀ hγbar hβ hC₆ hK hμγ
  have hαx : ∃ α : ℝ, α = (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γbar)))) / 2 := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ := hαx
  have hα0 : 0 < α := by
    rw [hα]; exact section5_stepsym_alpha_pos (by exact_mod_cast hn) (mul_pos hμ hγbar)
  have ha0 : 0 < min α 1 := lt_min hα0 one_pos
  have ha1 : min α 1 ≤ 1 := min_le_right _ _
  have hσβ : 0 < min (σ : ℝ) (β : ℝ) := lt_min (by exact_mod_cast hσ) (by exact_mod_cast hβ)
  obtain ⟨τ, δ, N, hτ, hτσβ, hδ, hNa, haN, hks, -⟩ :=
    section5_nonresonant_mesh (min α 1) (min (σ : ℝ) (β : ℝ)) ha0 ha1 hσβ
  have hτσ : τ ≤ (σ : ℝ) := hτσβ.trans (min_le_left _ _)
  have hτβ : τ ≤ (β : ℝ) := hτσβ.trans (min_le_right _ _)
  have hN : ∀ k : ℕ, k < N → 0 ≤ 1 / 2 - (k : ℝ) * τ / 2 ∧ ((k : ℝ) + 1) * τ + δ ≤ min α 1 ∧
      (μ * γbar ≠ 1 → τ ≤ (β : ℝ) + 2 * (1 / 2 - (k : ℝ) * τ / 2)) ∧
      (μ * γbar = 1 → τ ≤ 2 * (1 / 2 - (k : ℝ) * τ / 2)) := by
    intro k hk
    obtain ⟨hs0, -, hδk⟩ := hks k hk.le
    have hk' : k + 1 ≤ N := hk
    have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk'
    have hp : 1 + τ - 2 * (1 / 2 - (k : ℝ) * τ / 2) - min α 1 = ((k : ℝ) + 1) * τ - min α 1 := by
      ring
    rw [hp] at hδk
    have hlt : ((k : ℝ) + 1) * τ < min α 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk1 hτ.le) hNa
    rw [abs_of_neg (by linarith)] at hδk
    exact ⟨hs0, by linarith, fun _ => by linarith, fun h => absurd h hμγ⟩
  obtain ⟨C, hC, hB⟩ := s8iter_iterate hSW hAS hS3C hGS hT51 hD27 n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1
    hc₁ hk₀ hθ hθ1 hM γ₀ γbar β C₆ K hγ₀ hγbar hβ hC₆ hK α hα τ δ hτ hτσ hδ N hN
  obtain ⟨hs0, hs1, hδN⟩ := hks N le_rfl
  obtain ⟨C', hC', hB'⟩ := s8iter_step hSW hAS hS3C hT51 hD27 n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1
    hc₁ hk₀ hθ hθ1 hM γ₀ γbar β C₆ K hγ₀ hγbar hβ hC₆ hK τ (1 / 2 - (N : ℝ) * τ / 2) δ hτ hτσ hs0 hs1
    hδ (fun _ => by linarith) (fun h => absurd h hμγ) α hα hδN C hC hB
  have hp : 1 + τ - 2 * (1 / 2 - (N : ℝ) * τ / 2) = ((N : ℝ) + 1) * τ := by ring
  have e : min (min α 1) (1 + τ - 2 * (1 / 2 - (N : ℝ) * τ / 2)) = min α 1 := by
    rw [hp]; exact min_eq_left haN.le
  rw [e, hα] at hB'
  refine ⟨C', hC', ?_⟩
  intro ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW Γ g w V hbond hsol hV hVw hVbd hg0
    hgθ hglip hpkg j heven hodd
  exact hB' ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW Γ g w V hbond hsol hV hVw hVbd
    hg0 hgθ hglip hpkg j heven hodd

end PaperFormalization.Internal

end
