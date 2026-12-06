module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set

/-! # Section 3 normalized affine data: real arithmetic

Elementary real-number steps for the normalized affine data: the face identities of the affine
correction, the slope bound, and the arithmetic of clauses 4–7. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

/-- The affine correction solves the two face conditions at the centre. -/
theorem section3_affine_data_key {p q m g₀ g₁ A B : ℝ} (hpq : p - q ≠ 0)
    (hA : A = (g₀ - g₁) / (p - q))
    (hB : B = m + (p * (g₁ - m) - q * (g₀ - m)) / (p - q)) :
    A * p + B = g₀ ∧ A * q + B = g₁ := by
  constructor
  · calc A * p + B = m + ((g₀ - g₁) * p + (p * (g₁ - m) - q * (g₀ - m))) / (p - q) := by
          rw [hA, hB]; ring
      _ = m + (g₀ - m) * (p - q) / (p - q) := by ring
      _ = g₀ := by rw [mul_div_assoc, div_self hpq, mul_one]; ring
  · calc A * q + B = m + ((g₀ - g₁) * q + (p * (g₁ - m) - q * (g₀ - m))) / (p - q) := by
          rw [hA, hB]; ring
      _ = m + (g₁ - m) * (p - q) / (p - q) := by ring
      _ = g₁ := by rw [mul_div_assoc, div_self hpq, mul_one]; ring

/-- Size of the slope `A = Δ / D` when `D ≥ 2γ / M`. -/
theorem section3_affine_data_slope_le {M γ γ₀ D Δ A : ℝ} (hM : 0 < M) (hγ₀ : 0 < γ₀)
    (hγ : γ₀ ≤ γ) (hD : 2 * γ / M ≤ D) (hA : A = Δ / D) :
    γ * |A| ≤ M / 2 * |Δ| ∧ |A| ≤ M / (2 * γ₀) * |Δ| := by
  have hγpos : 0 < γ := lt_of_lt_of_le hγ₀ hγ
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hAabs : |A| * D = |Δ| := by
    rw [hA, abs_div, abs_of_pos hDpos, div_mul_cancel₀ _ hDpos.ne']
  have h1 : |A| * (2 * γ / M) ≤ |Δ| := by
    rw [← hAabs]; exact mul_le_mul_of_nonneg_left hD (abs_nonneg _)
  have h2 : γ * |A| = M / 2 * (|A| * (2 * γ / M)) := by
    calc γ * |A| = γ * |A| * (M / M) := by rw [div_self hM.ne', mul_one]
      _ = M / 2 * (|A| * (2 * γ / M)) := by ring
  have hγA : γ * |A| ≤ M / 2 * |Δ| := by
    rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine ⟨hγA, ?_⟩
  have h3 : γ₀ * |A| ≤ M / 2 * |Δ| :=
    le_trans (mul_le_mul_of_nonneg_right hγ (abs_nonneg _)) hγA
  have h4 : |A| ≤ M / 2 * |Δ| / γ₀ := by
    rw [le_div_iff₀ hγ₀]; linarith
  calc |A| ≤ M / 2 * |Δ| / γ₀ := h4
    _ = M / (2 * γ₀) * |Δ| := by ring

/-- Arithmetic of the correction bound on the `2r` patch (clause 4). -/
theorem section3_affine_data_correction_arith {Ce M γ₀ c₂ C₄ C r ε T ξn Δ B A s x₀ x₁ : ℝ}
    (hCe : 0 < Ce) (hM : 0 < M) (hγ₀ : 0 < γ₀) (hc₂ : 0 < c₂)
    (hC₄ : C₄ = 8 * Ce + M / (2 * γ₀) * (8 + 72 * c₂)) (hC₄C : C₄ ≤ C)
    (hs : |s| ≤ ε / 2 + x₀ + x₁) (hx₀ : x₀ ≤ c₂ * T) (hx₁ : x₁ ≤ c₂ * T)
    (hT : T ≤ 36 * r ^ 2) (hε : ε ≤ 16 * r ^ 2)
    (hB : |B| ≤ Ce * ξn * (Δ / 2)) (hξn : ξn ≤ 16 * r ^ 2)
    (hA : |A| ≤ M / (2 * γ₀) * Δ) (hΔ : 0 ≤ Δ) :
    |B + A * s| ≤ C * r ^ 2 * Δ := by
  have hcT : c₂ * T ≤ c₂ * (36 * r ^ 2) := mul_le_mul_of_nonneg_left hT hc₂.le
  have hs' : |s| ≤ (8 + 72 * c₂) * r ^ 2 := by linarith
  have hAs : |A * s| ≤ M / (2 * γ₀) * Δ * ((8 + 72 * c₂) * r ^ 2) := by
    rw [abs_mul]; exact mul_le_mul hA hs' (abs_nonneg _) (by positivity)
  have hB' : |B| ≤ Ce * (16 * r ^ 2) * (Δ / 2) :=
    hB.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξn hCe.le)
      (by positivity))
  calc |B + A * s| ≤ |B| + |A * s| := abs_add_le _ _
    _ ≤ Ce * (16 * r ^ 2) * (Δ / 2) + M / (2 * γ₀) * Δ * ((8 + 72 * c₂) * r ^ 2) :=
        add_le_add hB' hAs
    _ = C₄ * r ^ 2 * Δ := by rw [hC₄]; ring
    _ ≤ C * r ^ 2 * Δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₄C (sq_nonneg r)) hΔ

/-- Comparison of the data at the centre and at the origin (clauses 6–7). -/
theorem section3_affine_data_origin_arith {x₀ x₁ y₀ y₁ a₀ a₁ ρ r R : ℝ}
    (hc₀ : |x₀ - y₀| ≤ a₀ * (4 * ρ)) (hc₁ : |x₁ - y₁| ≤ a₁ * (4 * ρ)) (hr : 0 < r)
    (hrR : r ≤ R / 2) (hρ : 0 ≤ ρ) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) :
    r * |x₀ - x₁| ≤ r * |y₀ - y₁| + 2 * R * (ρ * (a₀ + a₁)) ∧
      |(x₀ + x₁) / 2 - (y₀ + y₁) / 2| ≤ 2 * (ρ * (a₀ + a₁)) := by
  have hX : 0 ≤ ρ * (a₀ + a₁) := by positivity
  have hΔle : |x₀ - x₁| ≤ |y₀ - y₁| + (a₀ + a₁) * (4 * ρ) := by
    have e : x₀ - x₁ = (y₀ - y₁) + (x₀ - y₀) - (x₁ - y₁) := by ring
    rw [e]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [neg_abs_le (y₀ - y₁), neg_abs_le (x₀ - y₀), le_abs_self (x₁ - y₁)]
    · linarith [le_abs_self (y₀ - y₁), le_abs_self (x₀ - y₀), neg_abs_le (x₁ - y₁)]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hΔle hr.le
    have h2 := mul_le_mul_of_nonneg_right hrR hX
    linarith
  · have e : (x₀ + x₁) / 2 - (y₀ + y₁) / 2 = ((x₀ - y₀) + (x₁ - y₁)) / 2 := by ring
    rw [e, abs_div, abs_two]
    have := abs_add_le (x₀ - y₀) (x₁ - y₁)
    linarith

/-- Arithmetic of the rescaled Hölder bound (clause 5). -/
theorem section3_affine_data_holder_arith {a a₀ a₁ ρ r c₂ KA R C₅ C γ A Δ Δ₀ : ℝ}
    (haG : a ≤ a₀ + a₁) (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hc₂ : 0 ≤ c₂) (hKA : 0 ≤ KA)
    (hR : 0 ≤ R) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hΔ₀ : 0 ≤ Δ₀)
    (hLA : (1 + γ) * A ≤ KA * Δ)
    (hrΔ : r * Δ ≤ r * Δ₀ + 2 * R * (ρ * (a₀ + a₁)))
    (hC₅ : C₅ = 3 + 6 * c₂ * KA * (1 + 2 * R)) (hC₅C : C₅ ≤ C) :
    3 * a * ρ + 6 * ((1 + γ) * A * c₂) * r ≤ C * (ρ * (a₀ + a₁) + r * Δ₀) := by
  have hX : 0 ≤ ρ * (a₀ + a₁) + r * Δ₀ := by positivity
  have e1 : (1 + γ) * A * c₂ * r ≤ c₂ * KA * (r * Δ) := by
    have := mul_le_mul_of_nonneg_right hLA (mul_nonneg hc₂ hr)
    linarith
  have e2 : c₂ * KA * (r * Δ) ≤ c₂ * KA * (r * Δ₀ + 2 * R * (ρ * (a₀ + a₁))) :=
    mul_le_mul_of_nonneg_left hrΔ (mul_nonneg hc₂ hKA)
  have e3 : a * ρ ≤ (a₀ + a₁) * ρ := mul_le_mul_of_nonneg_right haG hρ
  have hnn : 0 ≤ 3 * (r * Δ₀) + 6 * c₂ * KA * (ρ * (a₀ + a₁)) +
      12 * c₂ * KA * R * (r * Δ₀) := by positivity
  have e4 : 3 * a * ρ + 6 * ((1 + γ) * A * c₂) * r ≤
      C₅ * (ρ * (a₀ + a₁) + r * Δ₀) := by
    rw [hC₅]; linarith
  exact e4.trans (mul_le_mul_of_nonneg_right hC₅C hX)

end PaperFormalization.Internal
