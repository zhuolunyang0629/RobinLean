module

public import PaperFormalization.Internal.Section5MainStatements6
public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5UHStatementsA4s
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PaperFormalization.Internal.Section5MainStatements7
public import PaperFormalization.Internal.Section5MainIterSymStep
public import PaperFormalization.Internal.Section5MainIterSymIter
public import PaperFormalization.Internal.Section5MainStepSymArith
public import PaperFormalization.Internal.Section5NonresonantMesh
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Theorem 1.1, iteration: `main_iteration_symmetric_statement` from the symmetric step

`μγ ≠ 1`. Mesh `section5_nonresonant_mesh (a := min(α,1)) (σ := min(σ,β))`: `τ ≤ min(σ,β)`,
`Nτ < a < (N+1)τ`, `δ ≤ |(k+1)τ − a|` for `k ≤ N`. Start `q^{-1/2}`, then `N` symmetric steps
(`p_k = (k+1)τ < a`, resonance condition `τ ≤ β ≤ β + 2s_k`) to `q^{−s_N}`, and a last step with
`p_N = (N+1)τ > a`, giving the exponent `(a − 1)/2`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

/-- The symmetric iteration from the symmetric step. -/
theorem section5_main_iteration_symmetric_of_step (hSS : main_step_symmetric_statement) :
    main_iteration_symmetric_statement := by
  intro hT51 hS3 n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hk₀ hθ hθ1 hM γ hγ β C₆ K hβ hC₆ hK hμγ
  have hαx : ∃ α : ℝ, α = (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ)))) / 2 := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ := hαx
  have hα0 : 0 < α := by
    rw [hα]; exact section5_stepsym_alpha_pos (by exact_mod_cast hn) (mul_pos hμ hγ)
  have ha0 : 0 < min α 1 := lt_min hα0 one_pos
  have ha1 : min α 1 ≤ 1 := min_le_right _ _
  have hσβ : 0 < min (σ : ℝ) (β : ℝ) := lt_min (by exact_mod_cast hσ) (by exact_mod_cast hβ)
  have hmesh := section5_nonresonant_mesh (min α 1) (min (σ : ℝ) (β : ℝ)) ha0 ha1 hσβ
  obtain ⟨τ, δ, N, hτ, hτσβ, hδ, hNa, haN, hks, -⟩ := hmesh
  have hτσ : τ ≤ (σ : ℝ) := hτσβ.trans (min_le_left _ _)
  have hτβ : τ ≤ (β : ℝ) := hτσβ.trans (min_le_right _ _)
  have hN : ∀ k : ℕ, k < N → 0 ≤ 1 / 2 - (k : ℝ) * τ / 2 ∧ ((k : ℝ) + 1) * τ + δ ≤ min α 1 ∧
      (μ * γ ≠ 1 → τ ≤ (β : ℝ) + 2 * (1 / 2 - (k : ℝ) * τ / 2)) ∧
      (μ * γ = 1 → τ ≤ 2 * (1 / 2 - (k : ℝ) * τ / 2)) := by
    intro k hk
    have hkN := hks k hk.le
    obtain ⟨hs0, -, hδk⟩ := hkN
    have hk' : k + 1 ≤ N := hk
    have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk'
    have hp : 1 + τ - 2 * (1 / 2 - (k : ℝ) * τ / 2) - min α 1 = ((k : ℝ) + 1) * τ - min α 1 := by
      ring
    rw [hp] at hδk
    have hlt : ((k : ℝ) + 1) * τ < min α 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk1 hτ.le) hNa
    rw [abs_of_neg (by linarith)] at hδk
    exact ⟨hs0, by linarith, fun _ => by linarith, fun h => absurd h hμγ⟩
  have hit := section5_iters_iterate hSS hT51 hS3 n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hk₀ hθ
    hθ1 hM γ hγ β C₆ K hβ hC₆ hK α hα τ δ hτ hτσ hδ N hN
  obtain ⟨C, hC, hB⟩ := hit
  have hNN := hks N le_rfl
  obtain ⟨hs0, hs1, hδN⟩ := hNN
  have hst := section5_iters_step hSS hT51 hS3 n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hk₀ hθ hθ1
    hM γ hγ β C₆ K hβ hC₆ hK τ (1 / 2 - (N : ℝ) * τ / 2) δ hτ hτσ hs0 hs1 hδ
    (fun _ => by linarith) (fun h => absurd h hμγ) α hα hδN C hC hB
  obtain ⟨C', hC', hB'⟩ := hst
  have hp : 1 + τ - 2 * (1 / 2 - (N : ℝ) * τ / 2) = ((N : ℝ) + 1) * τ := by ring
  have e : min (min α 1) (1 + τ - 2 * (1 / 2 - (N : ℝ) * τ / 2)) = min α 1 := by
    rw [hp]; exact min_eq_left haN.le
  rw [e, hα] at hB'
  exact ⟨C', hC', hB'⟩

end PaperFormalization.Internal

end
