module

public import PaperFormalization.Internal.Section5MainIterSymStep
public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5UHStatementsA4s
public import PaperFormalization.Internal.Section5MainStatements6
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # Theorem 1.1, iteration: finitely many symmetric steps

Along the mesh `s_k = 1/2 − kτ/2`, step `k` uses `(σ', s) = (τ, s_k)`, so `p_k = (k+1)τ`; while
`p_k + δ ≤ min(α,1)` the new exponent is `(p_k − 1)/2 = −s_{k+1}`. After `N` steps the bound is
`|∇V| ≤ C q^{−s_N}`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

/-- `N` symmetric steps along the mesh `s_k = 1/2 − kτ/2` (all exponents below `min(α,1) − δ`). -/
theorem section5_iters_iterate (hSS : main_step_symmetric_statement)
    (hT51 : section5_reduced_decay_statement) (hS3 : section3_local_estimates_statement)
    (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hc₁ : 0 < c₁) (hk₀ : 0 < k₀) (hθ : 0 < θ) (hθ1 : θ < 1) (hM : ∀ i, 0 ≤ M i)
    (γ : ℝ) (hγ : 0 < γ) (β : ℝ≥0) (C₆ K : ℝ) (hβ : 0 < β) (hC₆ : 0 ≤ C₆) (hK : 0 ≤ K)
    (α : ℝ) (hα : α = (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ)))) / 2)
    (τ δ : ℝ) (hτ : 0 < τ) (hτσ : τ ≤ σ) (hδ : 0 < δ) (N : ℕ)
    (hN : ∀ k : ℕ, k < N → 0 ≤ 1 / 2 - (k : ℝ) * τ / 2 ∧ ((k : ℝ) + 1) * τ + δ ≤ min α 1 ∧
      (μ * γ ≠ 1 → τ ≤ (β : ℝ) + 2 * (1 / 2 - (k : ℝ) * τ / 2)) ∧
      (μ * γ = 1 → τ ≤ 2 * (1 / 2 - (k : ℝ) * τ / 2))) :
    ∃ C : ℝ, 0 ≤ C ∧ section5_iters_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ hγ β C₆ K C
      (-(1 / 2 - (N : ℝ) * τ / 2)) := by
  have key : ∀ m : ℕ, m ≤ N → ∃ C : ℝ, 0 ≤ C ∧
      section5_iters_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ hγ β C₆ K C
        (-(1 / 2 - (m : ℝ) * τ / 2)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hst := section5_iters_start hS3 n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hθ hθ1 hM γ hγ
        β C₆ K hK
      obtain ⟨C, hC, hB⟩ := hst
      refine ⟨C, hC, ?_⟩
      have e : -(1 / 2 - ((0 : ℕ) : ℝ) * τ / 2) = -(1 / 2 : ℝ) := by simp
      rw [e]
      exact hB
    | succ m ih =>
      intro hm
      have hmN : m < N := hm
      have hIH := ih hmN.le
      obtain ⟨C, hC, hB⟩ := hIH
      have hNm := hN m hmN
      obtain ⟨hs0, hlt, hr1, hr2⟩ := hNm
      have hmτ : 0 ≤ (m : ℝ) * τ := mul_nonneg (Nat.cast_nonneg m) hτ.le
      have hp : 1 + τ - 2 * (1 / 2 - (m : ℝ) * τ / 2) = ((m : ℝ) + 1) * τ := by ring
      have hδp : δ ≤ |1 + τ - 2 * (1 / 2 - (m : ℝ) * τ / 2) - min α 1| := by
        rw [hp, abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      have hst := section5_iters_step hSS hT51 hS3 n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hk₀ hθ
        hθ1 hM γ hγ β C₆ K hβ hC₆ hK τ (1 / 2 - (m : ℝ) * τ / 2) δ hτ hτσ hs0 (by linarith) hδ
        hr1 hr2 α hα hδp C hC hB
      obtain ⟨C', hC', hB'⟩ := hst
      refine ⟨C', hC'.le, ?_⟩
      have e : (min (min α 1) (1 + τ - 2 * (1 / 2 - (m : ℝ) * τ / 2)) - 1) / 2 =
          -(1 / 2 - ((m + 1 : ℕ) : ℝ) * τ / 2) := by
        rw [hp, min_eq_right (by linarith)]
        push_cast
        ring
      rw [← e]
      exact hB'
  exact key N le_rfl

end PaperFormalization.Internal

end
