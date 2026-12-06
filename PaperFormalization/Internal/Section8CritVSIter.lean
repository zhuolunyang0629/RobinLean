module

public import PaperFormalization.Internal.Section8CritVSStep

/-! # The critical symmetric iteration (Section 8; copy of the symmetric iteration chain): finitely many steps along the mesh

Along the mesh `s_k = 1/2 − kτ/2`, step `k` uses `(σ', s) = (τ, s_k)`, so `p_k = (k+1)τ`; while
`p_k + δ ≤ min(α,1)` the new exponent is `−s_{k+1}`. Copy of `section5_iters_iterate` over `s8critvs_step`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5 PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- `N` steps along the mesh `s_k = 1/2 − kτ/2`. -/
theorem s8critvs_iterate (hSW : s8_weighted_symmetric_statement) (hAS : s8_step_symmetric_statement)
    (hS3C : s8_centre_gradient_statement) (hGS : s8_grad_start_statement)
    (hT51 : section5_reduced_decay_statement) (hD27 : section3_dong27_laminate_statement)
    (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hc₁ : 0 < c₁) (hk₀ : 0 < k₀) (hθ : 0 < θ) (hθ1 : θ < 1) (hM : ∀ i, 0 ≤ M i)
    (γ₀ γbar : ℝ) (β : ℝ≥0) (C₆ K : ℝ) (hγ₀ : 0 < γ₀) (hγbar : 0 < γbar) (hβ : 0 < β)
    (hC₆ : 0 ≤ C₆) (hK : 0 ≤ K)
    (α : ℝ) (hα : α = (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γbar)))) / 2)
    (τ δ : ℝ) (hτ : 0 < τ) (hτσ : τ ≤ σ) (hδ : 0 < δ) (N : ℕ)
    (hN : ∀ k : ℕ, k < N → 0 ≤ 1 / 2 - (k : ℝ) * τ / 2 ∧ ((k : ℝ) + 1) * τ + δ ≤ min α 1 ∧
      (μ * γbar ≠ 1 → τ ≤ (β : ℝ) + 2 * (1 / 2 - (k : ℝ) * τ / 2)) ∧
      (μ * γbar = 1 → τ ≤ 2 * (1 / 2 - (k : ℝ) * τ / 2))) :
    ∃ C : ℝ, 0 ≤ C ∧ s8critvs_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ₀ γbar β C₆ K C
      (-(1 / 2 - (N : ℝ) * τ / 2)) := by
  have key : ∀ m : ℕ, m ≤ N → ∃ C : ℝ, 0 ≤ C ∧
      s8critvs_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ₀ γbar β C₆ K C
        (-(1 / 2 - (m : ℝ) * τ / 2)) := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨C, hC, hB⟩ := s8critvs_start hGS hD27 n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hθ hθ1 hM
        γ₀ γbar β C₆ K hγ₀ hK
      refine ⟨C, hC, ?_⟩
      have e : -(1 / 2 - ((0 : ℕ) : ℝ) * τ / 2) = -(1 / 2 : ℝ) := by simp
      rw [e]
      exact hB
    | succ m ih =>
      intro hm
      have hmN : m < N := hm
      obtain ⟨C, hC, hB⟩ := ih hmN.le
      obtain ⟨hs0, hlt, hr1, hr2⟩ := hN m hmN
      have hmτ : 0 ≤ (m : ℝ) * τ := mul_nonneg (Nat.cast_nonneg m) hτ.le
      have hp : 1 + τ - 2 * (1 / 2 - (m : ℝ) * τ / 2) = ((m : ℝ) + 1) * τ := by ring
      have hδp : δ ≤ |1 + τ - 2 * (1 / 2 - (m : ℝ) * τ / 2) - min α 1| := by
        rw [hp, abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      obtain ⟨C', hC', hB'⟩ := s8critvs_step hSW hAS hS3C hT51 hD27 n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1
        hc₁ hk₀ hθ hθ1 hM γ₀ γbar β C₆ K hγ₀ hγbar hβ hC₆ hK τ (1 / 2 - (m : ℝ) * τ / 2) δ hτ hτσ hs0
        (by linarith) hδ hr1 hr2 α hα hδp C hC hB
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
