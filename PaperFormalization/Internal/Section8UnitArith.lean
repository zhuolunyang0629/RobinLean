module

public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Internal.Section8StatementsTop
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real

/-! # Section 8 unit assembly: arithmetic and structural lemmas

Helpers for UNIT-VS / UNIT-VG: positivity of the reference
coefficient `γ̄ = 2/(g₀(0)⁻¹ + g₁(0)⁻¹)` from the contact point, monotonicity of the quantitative
face-bonding class in its bound, the three-clause (log-branch) conclusion of Theorem 8.2 from a
bounded estimate when `q < 1/2`, and the strict bound `q < 1/2` on the thin region when `R₀ ≤ 1`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section3 PaperFormalization.Section4
  PaperFormalization.Section5 PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- `γ̄ > 0` from the lower bound of `g` at the contact point `0 ∈ ∂Bᵢ` (read through `hfaces`). -/
theorem section8_unit_gbar_pos {n : ℕ}
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (R₀ γ₀ : ℝ) (g : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hR₀ : 0 < R₀) (hγ₀ : 0 < γ₀) (hh0 : ∀ i, h i 0 = 0)
    (hfaces : ∀ i, section3Graph 0 Q 0 R₀ h i ⊆ frontier (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hg_lower : ∀ i, ∀ y ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))), γ₀ ≤ g i y) :
    0 < 2 / ((g 0 0)⁻¹ + (g 1 0)⁻¹) := by
  have hpos : ∀ i, 0 < g i 0 := by
    intro i
    have hmem : (0 : EuclideanSpace ℝ (Fin n)) ∈ section3Graph 0 Q 0 R₀ h i := by
      refine ⟨by simpa using hR₀, ?_⟩
      simp [hh0 i]
    exact lt_of_lt_of_le hγ₀ (hg_lower i 0 (hfaces i hmem))
  have h0 := inv_pos.2 (hpos 0)
  have h1 := inv_pos.2 (hpos 1)
  positivity

/-- The quantitative face-bonding class is monotone in the bound `Λ`. -/
theorem section8_faceBonding_mono {d : ℕ} {R γ₀ Λ Λ' : ℝ}
    {Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} (hΛ : Λ ≤ Λ') (hΓ : s8FaceBonding R γ₀ Λ Γ) :
    s8FaceBonding R γ₀ Λ' Γ := by
  intro i
  obtain ⟨h1, h2, h3, h4⟩ := hΓ i
  refine ⟨fun t ht => ⟨(h1 t ht).1, (h1 t ht).2.trans hΛ⟩, h2, fun t ht => (h3 t ht).trans hΛ,
    fun t ht t' ht' => (h4 t ht t' ht').trans
      (mul_le_mul_of_nonneg_right hΛ (norm_nonneg _))⟩

/-- Strict bound `q < 1/2` for `q = ε + s²`, `ε < R₀/4`, `0 ≤ s < R₀/2`, `R₀ ≤ 1`. -/
theorem section8_unit_q_lt_half (ε R₀ s : ℝ) (hε_small : ε < R₀ / 4) (hs0 : 0 ≤ s)
    (hs : s < R₀ / 2) (hR₀ : 0 < R₀) (hR₀1 : R₀ ≤ 1) : ε + s ^ 2 < 1 / 2 := by
  have h2 : s ^ 2 < (R₀ / 2) ^ 2 := pow_lt_pow_left₀ hs hs0 (by norm_num)
  nlinarith only [h2, hε_small, hR₀, hR₀1]

/-- Theorem 8.2 clauses at `Aφ = 1` (the critical clause from the bounded estimate since `q < 1/2`). -/
theorem section8_unit_general_clauses (c γ α₀ C₀ C q G : ℝ) (Aφ : ℝ≥0∞) (hA : Aφ = 1)
    (hle : γ ≤ c ↔ 1 ≤ α₀) (hgt : c < γ ↔ α₀ < 1) (hq : 0 < q) (hq2 : q < 1 / 2)
    (hC : 0 ≤ C) (hC₀ : C₀ ≤ C) (hClog : C₀ ≤ C * Real.log 2)
    (hG : G ≤ C₀ * q ^ ((min α₀ 1 - 1) / 2)) :
    (γ < c → ENNReal.ofReal G ≤ ENNReal.ofReal C * Aφ) ∧
    (γ = c → ENNReal.ofReal G ≤ ENNReal.ofReal (C * |Real.log q|) * Aφ) ∧
    (c < γ → ENNReal.ofReal G ≤ ENNReal.ofReal (C * q ^ ((α₀ - 1) / 2)) * Aφ) := by
  subst hA
  simp only [mul_one]
  have hbd : γ ≤ c → G ≤ C₀ := by
    intro h
    have hmin : min α₀ 1 = 1 := min_eq_right (hle.1 h)
    rw [hmin, sub_self, zero_div, Real.rpow_zero, mul_one] at hG
    exact hG
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact ENNReal.ofReal_le_ofReal ((hbd h.le).trans hC₀)
  · apply ENNReal.ofReal_le_ofReal
    have hlog : Real.log 2 ≤ |Real.log q| := by
      have h1 : Real.log q < Real.log (1 / 2) := Real.log_lt_log hq hq2
      have h2 : Real.log (1 / 2) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      have h3 : Real.log q < 0 := by
        have : 0 < Real.log 2 := Real.log_pos (by norm_num)
        linarith only [h1, h2, this]
      rw [abs_of_neg h3]; linarith only [h1, h2]
    calc G ≤ C₀ := hbd h.le
      _ ≤ C * Real.log 2 := hClog
      _ ≤ C * |Real.log q| := mul_le_mul_of_nonneg_left hlog hC
  · have hmin : min α₀ 1 = α₀ := min_eq_left (hgt.1 h).le
    rw [hmin] at hG
    exact ENNReal.ofReal_le_ofReal
      (hG.trans (mul_le_mul_of_nonneg_right hC₀ (Real.rpow_nonneg hq.le _)))

end PaperFormalization.Internal

end
