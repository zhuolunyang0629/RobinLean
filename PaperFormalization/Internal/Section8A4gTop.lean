module

public import PaperFormalization.Internal.Section8A4gCore
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Section 8, the general thin plus-phase: `section8_thin_plus_phase_general_of_nodes`

Variable analogue of `section5_thin_plus_phase_general_of_vertical`: for the fixed reduced coefficient
`γ̄`, `a₀ = min(α₀(μγ̄), 1)`, `σ' ∈ {m, m/2}` with `m = min(σ, θ)` and `σ' ≠ a₀`, `δ₀ = |σ' − a₀|`,
`β = min(a₀, σ')`; all constants are chosen after `γ̄`. The variable Theorem 3.1, the initial gradient bound (unused: the first estimate of the variable Theorem 3.1 is rederived in
`section8_a4g_grad_start`), the vertical bound and the crude weighted step enter as hypotheses of the contract. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

theorem section8_thin_plus_phase_general_of_nodes :
    A52.s8_thin_plus_phase_general_of_nodes_statement := by
  intro hT31 hGS hA2 hSW hT51 hD hGT n hn γ₀ Λ μ R c₁ σ θ M hμ hR hσ hσ1 hγ₀ hc₁ hθ hθ1 hM γ hγ
  have hα₀ : 0 < (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γ))) / 2 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h8 : 0 < 8 / (μ * γ) := by positivity
    have : (n : ℝ) - 1 < Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γ)) := by
      rw [Real.lt_sqrt (by linarith)]; linarith
    linarith
  set a₀ := min ((-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γ))) / 2) 1 with ha₀
  have ha₀pos : 0 < a₀ := lt_min hα₀ one_pos
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ≥0, m = min σ θ := ⟨_, rfl⟩
  have hmpos : 0 < m := by rw [hmdef]; exact lt_min hσ hθ
  have hmσ : m ≤ σ := by rw [hmdef]; exact min_le_left _ _
  have hmθ : m ≤ θ := by rw [hmdef]; exact min_le_right _ _
  -- nonresonance: `σ' ∈ {m, m/2}` with `σ' ≠ a₀`
  obtain ⟨σ', hσ'0, hσ'm, hne⟩ : ∃ σ' : ℝ≥0, 0 < σ' ∧ σ' ≤ m ∧ (σ' : ℝ) ≠ a₀ := by
    have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hb2 : ((m / 2 : ℝ≥0) : ℝ) = (m : ℝ) / 2 := by simp [NNReal.coe_div]
    by_cases hm : (m : ℝ) = a₀
    · refine ⟨m / 2, by positivity, ?_, ?_⟩
      · rw [← NNReal.coe_le_coe, hb2]; linarith
      · rw [hb2, ← hm]; intro h2; linarith
    · exact ⟨m, hmpos, le_rfl, hm⟩
  have hp : 1 + (σ' : ℝ) - 2 * (1 / 2 : ℝ) = σ' := by ring
  have hpa : 1 + (σ' : ℝ) - 2 * (1 / 2 : ℝ) ≠ a₀ := by rw [hp]; exact hne
  have hδ₀ : 0 < |1 + (σ' : ℝ) - 2 * (1 / 2 : ℝ) - a₀| := abs_pos.2 (sub_ne_zero.2 hpa)
  have hσ'r : (0 : ℝ) < σ' := by exact_mod_cast hσ'0
  have hβ0 : 0 ≤ min a₀ (1 + (σ' : ℝ) - 2 * (1 / 2 : ℝ)) :=
    le_min ha₀pos.le (by rw [hp]; exact hσ'r.le)
  have hβσ' : ((Real.toNNReal (min a₀ (1 + (σ' : ℝ) - 2 * (1 / 2 : ℝ))) : ℝ≥0) : ℝ) ≤ σ' := by
    rw [Real.coe_toNNReal _ hβ0]; exact (min_le_right _ _).trans (le_of_eq hp)
  obtain ⟨C, hC, hcore⟩ := section8_a4g_core hT51 hD hT31 hGT hA2 hSW n hn γ₀ Λ μ R c₁ σ θ M hμ hR hσ hσ1
    hγ₀ hc₁ hθ hθ1 hM γ hγ σ' hσ'0 (hσ'm.trans hmσ) (hσ'm.trans hmθ) _ hδ₀ hpa le_rfl
    (Real.toNNReal (min a₀ (1 + (σ' : ℝ) - 2 * (1 / 2 : ℝ)))) (Real.coe_toNNReal _ hβ0)
  refine ⟨Real.toNNReal (min a₀ (1 + (σ' : ℝ) - 2 * (1 / 2 : ℝ))), ?_, ?_, ?_, C, hC, hcore⟩
  · exact Real.toNNReal_pos.2 (lt_min ha₀pos (by rw [hp]; exact hσ'r))
  · rw [← NNReal.coe_le_coe]
    exact hβσ'.trans (by exact_mod_cast hσ'm.trans hmσ)
  · rw [← NNReal.coe_le_coe]
    exact hβσ'.trans (by exact_mod_cast hσ'm.trans hmθ)

end PaperFormalization.Internal
