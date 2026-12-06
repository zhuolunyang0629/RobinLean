module

public import PaperFormalization.Internal.Section8CritVSIter
public import PaperFormalization.Internal.Section5MainCritArith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! # The critical symmetric iteration (Section 8): `N` abstract steps at `μγ̄ = 1`

`τ = 1/(N+1) ≤ σ/2`; `N` steps give `|∇V| ≤ K_N q^{−τ/2}`. Copy of `section5_crit_iter` over
`s8critvs_iterate` (the `τ < 1` strictness is recorded for the crude weighted step (symmetric case) at `s = τ/2 < 1/2`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5 PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- `N` abstract steps at `μγ̄ = 1`: `|∇V| ≤ K_N q^{−τ/2}` with `0 < 2τ ≤ σ`. -/
theorem s8critvs_kn (hSW : s8_weighted_symmetric_statement) (hAS : s8_step_symmetric_statement)
    (hS3C : s8_centre_gradient_statement) (hGS : s8_grad_start_statement)
    (hT51 : section5_reduced_decay_statement) (hD27 : section3_dong27_laminate_statement)
    (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hc₁ : 0 < c₁) (hk₀ : 0 < k₀) (hθ : 0 < θ) (hθ1 : θ < 1) (hM : ∀ i, 0 ≤ M i)
    (γ₀ γbar : ℝ) (β : ℝ≥0) (C₆ K : ℝ) (hγ₀ : 0 < γ₀) (hγbar : 0 < γbar) (hβ : 0 < β)
    (hC₆ : 0 ≤ C₆) (hK : 0 ≤ K) (hμγ : μ * γbar = 1) :
    ∃ τ KN : ℝ, 0 < τ ∧ 2 * τ ≤ (σ : ℝ) ∧ τ < 1 ∧ 0 ≤ KN ∧
      s8critvs_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ₀ γbar β C₆ K KN (-(τ / 2)) := by
  have hσ0 : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hσ1' : (σ : ℝ) < 1 := by exact_mod_cast hσ1
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (σ : ℝ))
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτdef]; positivity
  have hNτ : ((N : ℝ) + 1) * τ = 1 := by rw [hτdef]; field_simp [hN1.ne']
  have hτσ2 : 2 * τ ≤ (σ : ℝ) := by
    have h1 : 2 < (N : ℝ) * σ := by rwa [div_lt_iff₀ hσ0] at hN
    have e : ((N : ℝ) + 1) * (2 * τ) = 2 := by linear_combination 2 * hNτ
    nlinarith
  have hτ1 : τ < 1 := by linarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γbar)))) / 2 := ⟨_, rfl⟩
  have hα1 : α = 1 := by rw [hα]; exact section5_crit_alpha_eq_one (by exact_mod_cast hn) hμγ
  have hNk : ∀ k : ℕ, k < N → 0 ≤ 1 / 2 - (k : ℝ) * τ / 2 ∧ ((k : ℝ) + 1) * τ + τ ≤ min α 1 ∧
      (μ * γbar ≠ 1 → τ ≤ (β : ℝ) + 2 * (1 / 2 - (k : ℝ) * τ / 2)) ∧
      (μ * γbar = 1 → τ ≤ 2 * (1 / 2 - (k : ℝ) * τ / 2)) := by
    intro k hk
    have hk' : (k : ℝ) + 2 ≤ (N : ℝ) + 1 := by exact_mod_cast (show k + 2 ≤ N + 1 by omega)
    have h1 : ((k : ℝ) + 2) * τ ≤ 1 := by
      rw [← hNτ]; exact mul_le_mul_of_nonneg_right hk' hτ0.le
    have e1 : ((k : ℝ) + 2) * τ = (k : ℝ) * τ + 2 * τ := by ring
    have e2 : ((k : ℝ) + 1) * τ = (k : ℝ) * τ + τ := by ring
    rw [hα1, min_self]
    exact ⟨by linarith, by linarith, fun h => absurd hμγ h, fun _ => by linarith⟩
  obtain ⟨KN, hKN, hBN⟩ := s8critvs_iterate hSW hAS hS3C hGS hT51 hD27 n hn μ R₀ c₁ k₀ σ θ M hμ hR₀
    hσ hσ1 hc₁ hk₀ hθ hθ1 hM γ₀ γbar β C₆ K hγ₀ hγbar hβ hC₆ hK α hα τ τ hτ0 (by linarith) hτ0 N hNk
  have hsN : 1 / 2 - (N : ℝ) * τ / 2 = τ / 2 := by
    have e : ((N : ℝ) + 1) * τ = (N : ℝ) * τ + τ := by ring
    linarith
  rw [hsN] at hBN
  exact ⟨τ, KN, hτ0, hτσ2, hτ1, hKN, hBN⟩

end PaperFormalization.Internal

end
