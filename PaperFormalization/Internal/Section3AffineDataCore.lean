module

public import PaperFormalization.Internal.Section3PlanStatementsD
import PaperFormalization.Internal.Section3PatchGeometry
import PaperFormalization.Internal.Section3AffineDataArith
import PaperFormalization.Internal.Section3AffineDataAux
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Section 3 normalized affine data: clauses 1–4

The denominator `p - q`, vanishing of the normalized data at the centre, the slope bounds, the
quadratic bound on `B₀ - m`, and the correction bound on the `2r` patch. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- Clauses 1–3: the denominator `p - q` is positive, the normalized data vanish at the
centre, and the two slope bounds. -/
theorem section3_affine_data_centre {d : ℕ} {γ₀ R c₁ c₂ M ε γ m p q A₀ B₀ : ℝ}
    {h g gt : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hγ₀ : 0 < γ₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hM : M = Real.sqrt (1 + c₂ ^ 2))
    (hε : 0 < ε) (hγ : γ₀ ≤ γ) (hg : section3_graph_geometry R c₁ c₂ h)
    (hξ : ξ ∈ Metric.ball 0 R)
    (hp : p = ε / 2 + h 0 ξ + γ / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2))
    (hq : q = -ε / 2 + h 1 ξ - γ / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2))
    (hA : A₀ = (g 0 ξ - g 1 ξ) / (p - q))
    (hB : B₀ = m + (p * (g 1 ξ - m) - q * (g 0 ξ - m)) / (p - q))
    (hgt : ∀ i t, gt i t = g i t - B₀ - A₀ * ((if i = 0 then ε / 2 else -ε / 2) + h i t) -
        γ * ((if i = 0 then A₀ else -A₀) / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))) :
    0 < p - q ∧ (∀ i, gt i ξ = 0) ∧ γ * |A₀| ≤ M / 2 * |g 0 ξ - g 1 ξ| ∧
      |A₀| ≤ M / (2 * γ₀) * |g 0 ξ - g 1 ξ| := by
  have hγpos : 0 < γ := lt_of_lt_of_le hγ₀ hγ
  have hM0 : 0 < M := by rw [hM]; exact Real.sqrt_pos.2 (by positivity)
  have hpq : 2 * γ / M ≤ p - q := by
    rw [hM, hp, hq]
    exact section3_affine_data_pq_lower hg hc₁ hc₂ hε hγpos hξ
  have hpq0 : 0 < p - q := lt_of_lt_of_le (by positivity) hpq
  obtain ⟨hγA, hAle⟩ := section3_affine_data_slope_le hM0 hγ₀ hγ hpq hA
  obtain ⟨hkey0, hkey1⟩ := section3_affine_data_key hpq0.ne' hA hB
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hzero0 : gt 0 ξ = 0 := by
    rw [hgt, ite_eq_left rfl, ite_eq_left rfl]
    rw [hp] at hkey0
    linear_combination (-1 : ℝ) * hkey0
  have hzero1 : gt 1 ξ = 0 := by
    rw [hgt, ite_eq_right h10, ite_eq_right h10]
    rw [hq] at hkey1
    linear_combination (-1 : ℝ) * hkey1
  exact ⟨hpq0, Fin.forall_fin_two.2 ⟨hzero0, hzero1⟩, hγA, hAle⟩

/-- The constant part `B₀ - m` of the affine correction is quadratically small at the centre
(from `section3_affine_estimates`, applied to the antisymmetric data `gᵢ - m`). -/
theorem section3_affine_data_Bm {d : ℕ} {γ₀ R c₁ c₂ Ce : ℝ}
    (hest : ∀ (ε γ : ℝ) (h g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
      (ξ : EuclideanSpace ℝ (Fin d)),
      0 < ε → γ₀ ≤ γ → section3_graph_geometry R c₁ c₂ h →
      ξ ∈ Metric.ball 0 R → g 1 ξ = -g 0 ξ →
      let p := ε / 2 + h 0 ξ + γ / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2)
      let q := -ε / 2 + h 1 ξ - γ / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2)
      let A := (g 0 ξ - g 1 ξ) / (p - q)
      let B := (p * g 1 ξ - q * g 0 ξ) / (p - q)
      |A| ≤ Ce * |g 0 ξ| ∧ |B| ≤ Ce * ‖ξ‖ ^ 2 * |g 0 ξ|)
    {ε γ m p q B₀ : ℝ} {h g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} (hε : 0 < ε) (hγ : γ₀ ≤ γ)
    (hg : section3_graph_geometry R c₁ c₂ h) (hξ : ξ ∈ Metric.ball 0 R)
    (hm : m = (g 0 ξ + g 1 ξ) / 2)
    (hp : p = ε / 2 + h 0 ξ + γ / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2))
    (hq : q = -ε / 2 + h 1 ξ - γ / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2))
    (hB : B₀ = m + (p * (g 1 ξ - m) - q * (g 0 ξ - m)) / (p - q)) :
    |B₀ - m| ≤ Ce * ‖ξ‖ ^ 2 * (|g 0 ξ - g 1 ξ| / 2) := by
  have hanti : (fun i t => g i t - m) 1 ξ = -((fun i t => g i t - m) 0 ξ) := by
    show g 1 ξ - m = -(g 0 ξ - m)
    rw [hm]; ring
  have h2 := (hest ε γ h (fun i t => g i t - m) ξ hε hγ hg hξ hanti).2
  have heq : B₀ - m = (p * (g 1 ξ - m) - q * (g 0 ξ - m)) / (p - q) := by
    rw [hB]; ring
  have hhalf : |g 0 ξ - m| = |g 0 ξ - g 1 ξ| / 2 := by
    rw [hm, show g 0 ξ - (g 0 ξ + g 1 ξ) / 2 = (g 0 ξ - g 1 ξ) / 2 by ring, abs_div,
      abs_two]
  rw [heq, ← hhalf, hp, hq]
  exact h2

/-- Clause 4: the affine correction is `O(r² |Δg(ξ)|)` on the `2r` patch. -/
theorem section3_affine_data_clause4 {d : ℕ} {R c₁ c₂ Ce M γ₀ C₄ C ε r Δ A₀ Bm : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hCe : 0 < Ce) (hM : 0 < M) (hγ₀ : 0 < γ₀) (hc₂ : 0 < c₂)
    (hC₄ : C₄ = 8 * Ce + M / (2 * γ₀) * (8 + 72 * c₂)) (hC₄C : C₄ ≤ C)
    (hg : section3_graph_geometry R c₁ c₂ h) (hξr : ‖ξ‖ ≤ 4 * r) (hε16 : ε ≤ 16 * r ^ 2)
    (hlegal : ‖ξ‖ + 2 * r ≤ R) (hξ16 : ‖ξ‖ ^ 2 ≤ 16 * r ^ 2)
    (hBm : |Bm| ≤ Ce * ‖ξ‖ ^ 2 * (Δ / 2)) (hA : |A₀| ≤ M / (2 * γ₀) * Δ) (hΔ : 0 ≤ Δ) :
    ∀ t ∈ Metric.ball ξ (2 * r), ∀ s : ℝ, |s| ≤ ε / 2 + |h 0 t| + |h 1 t| →
      |Bm + A₀ * s| ≤ C * r ^ 2 * Δ := by
  intro t ht s hs
  obtain ⟨-, htR, ht6⟩ := section3_patch_point hξr hlegal ht
  have hq0 := section3_graph_value_quadratic_bound hg hc₂ (i := 0) htR
  have hq1 := section3_graph_value_quadratic_bound hg hc₂ (i := 1) htR
  have ht36 : ‖t‖ ^ 2 ≤ 36 * r ^ 2 := by
    calc ‖t‖ ^ 2 ≤ (6 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg t) ht6 2
      _ = 36 * r ^ 2 := by ring
  exact section3_affine_data_correction_arith hCe hM hγ₀ hc₂ hC₄ hC₄C hs hq0 hq1 ht36
    hε16 hBm hξ16 hA hΔ

end PaperFormalization.Internal
