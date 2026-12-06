module

public import PaperFormalization.Internal.Section8StatementsTop
public import PaperFormalization.Internal.Section3AffineDataAux
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Section 8, the first estimate: the variable normalized affine data (scalar part)

Step 1 of the variable first estimate subtracts `B + A xₙ` with `A, B` solving the Robin data at
the origin with `Γᵢ(0)`: `A = (g₀(0) − g₁(0))/(ε + Γ₀(0) + Γ₁(0))`, `B = cΓ` (the Robin-weighted
centre). This module gives the increment bound of the new data on `ball 0 R`, their vanishing at
the origin, and the scalar bounds on `A` and on the affine correction over the `2r` patch. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal
open PaperFormalization.Section3
open PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- A face coefficient of the bonding class is `Λ`-Lipschitz on `ball 0 R`. -/
theorem section8E1_gamma_sub_le {d : ℕ} {R γ₀ Λ : ℝ} {Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΓ : s8FaceBonding R γ₀ Λ Γ) (i : Fin 2)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 R) (hy : y ∈ Metric.ball 0 R) :
    |Γ i x - Γ i y| ≤ Λ * ‖x - y‖ := by
  have := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) R).norm_image_sub_le_of_norm_fderiv_le
    (f := Γ i) (x := y) (y := x)
    (fun z hz => ((hΓ i).2.1.differentiableOn_one).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz))
    (fun z hz => (hΓ i).2.2.1 z hz) hy hx
  simpa [Real.norm_eq_abs] using this

/-- The weighted area factor `Γᵢ / √(1 + |∇hᵢ|²)` is `(Λ + Λ c₂)`-Lipschitz on `ball 0 R`. -/
theorem section8E1_ratio_sub_le {d : ℕ} {R c₁ c₂ γ₀ Λ : ℝ}
    {h Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (hc₂ : 0 < c₂) (hγ₀ : 0 < γ₀)
    (hΓ : s8FaceBonding R γ₀ Λ Γ) (i : Fin 2)
    {t t' : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Metric.ball 0 R) (ht' : t' ∈ Metric.ball 0 R) :
    |Γ i t * (1 / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) -
      Γ i t' * (1 / Real.sqrt (1 + ‖fderiv ℝ (h i) t'‖ ^ 2))| ≤ (Λ + Λ * c₂) * ‖t - t'‖ := by
  have hΓt' := (hΓ i).1 t' ht'
  have hΛ : 0 ≤ Λ := (hγ₀.trans_le hΓt'.1).le.trans hΓt'.2
  have hΓabs : |Γ i t'| ≤ Λ := by
    rw [abs_of_pos (hγ₀.trans_le hΓt'.1)]
    exact hΓt'.2
  have hss : |1 / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) -
      1 / Real.sqrt (1 + ‖fderiv ℝ (h i) t'‖ ^ 2)| ≤ c₂ * ‖t - t'‖ :=
    (section3_inv_sqrt_one_add_sq_sub_le _ _).trans
      ((abs_norm_sub_norm_le _ _).trans (section3_graph_deriv_sub_le hg hc₂ i ht ht'))
  have hΓΓ := section8E1_gamma_sub_le hΓ i ht ht'
  set s := 1 / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) with hs
  set s' := 1 / Real.sqrt (1 + ‖fderiv ℝ (h i) t'‖ ^ 2) with hs'
  have hsq : 0 < Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one hsq, Real.one_le_sqrt]
    nlinarith [sq_nonneg ‖fderiv ℝ (h i) t‖]
  have hsplit : Γ i t * s - Γ i t' * s' = (Γ i t - Γ i t') * s + Γ i t' * (s - s') := by ring
  have hn : 0 ≤ ‖t - t'‖ := norm_nonneg _
  rw [hsplit]
  calc |(Γ i t - Γ i t') * s + Γ i t' * (s - s')|
      ≤ |Γ i t - Γ i t'| * s + |Γ i t'| * |s - s'| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg hs0]
    _ ≤ Λ * ‖t - t'‖ * 1 + Λ * (c₂ * ‖t - t'‖) := by
        refine add_le_add (mul_le_mul hΓΓ hs1 hs0 (mul_nonneg hΛ hn)) ?_
        exact mul_le_mul hΓabs hss (abs_nonneg _) hΛ
    _ = (Λ + Λ * c₂) * ‖t - t'‖ := by ring

/-- Increment of the variable normalized data on `ball 0 R`. -/
theorem section8E1_datum_sub_le {d : ℕ} {R c₁ c₂ γ₀ Λ : ℝ}
    {h Γ g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (hc₂ : 0 < c₂) (hγ₀ : 0 < γ₀)
    (hΓ : s8FaceBonding R γ₀ Λ Γ) (ε A B : ℝ) (i : Fin 2)
    {t t' : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Metric.ball 0 R) (ht' : t' ∈ Metric.ball 0 R) :
    |(g i t - B - A * ((if i = 0 then ε / 2 else -ε / 2) + h i t) -
        Γ i t * ((if i = 0 then A else -A) / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))) -
      (g i t' - B - A * ((if i = 0 then ε / 2 else -ε / 2) + h i t') -
        Γ i t' * ((if i = 0 then A else -A) / Real.sqrt (1 + ‖fderiv ℝ (h i) t'‖ ^ 2)))| ≤
      |g i t - g i t'| + |A| * (c₂ + Λ + Λ * c₂) * ‖t - t'‖ := by
  set σ : ℝ := if i = 0 then A else -A with hσdef
  have hσ : |σ| = |A| := by
    by_cases hi : i = 0
    · rw [hσdef, ite_eq_left hi]
    · rw [hσdef, ite_eq_right hi, abs_neg]
  set e : ℝ := if i = 0 then ε / 2 else -ε / 2 with he
  have hsplit : (g i t - B - A * (e + h i t) -
        Γ i t * (σ / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))) -
      (g i t' - B - A * (e + h i t') -
        Γ i t' * (σ / Real.sqrt (1 + ‖fderiv ℝ (h i) t'‖ ^ 2))) =
      (g i t - g i t') - A * (h i t - h i t') -
        σ * (Γ i t * (1 / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) -
          Γ i t' * (1 / Real.sqrt (1 + ‖fderiv ℝ (h i) t'‖ ^ 2))) := by ring
  rw [hsplit]
  have hh := section3_graph_value_sub_le hg hc₂ i ht ht'
  have hr := section8E1_ratio_sub_le hg hc₂ hγ₀ hΓ i ht ht'
  calc _ ≤ |g i t - g i t'| + |A * (h i t - h i t')| +
        |σ * (Γ i t * (1 / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) -
          Γ i t' * (1 / Real.sqrt (1 + ‖fderiv ℝ (h i) t'‖ ^ 2)))| :=
        section3_abs_sub_sub_le _ _ _
    _ ≤ |g i t - g i t'| + |A| * (c₂ * ‖t - t'‖) + |A| * ((Λ + Λ * c₂) * ‖t - t'‖) := by
        rw [abs_mul, abs_mul, hσ]
        gcongr
    _ = |g i t - g i t'| + |A| * (c₂ + Λ + Λ * c₂) * ‖t - t'‖ := by ring

/-- The variable normalized data vanish at the origin. -/
theorem section8E1_datum_zero {d : ℕ} {R c₁ c₂ : ℝ} {h Γ g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) {ε A B : ℝ} (hden : 0 < ε + Γ 0 0 + Γ 1 0)
    (hA : A * (ε + Γ 0 0 + Γ 1 0) = g 0 0 - g 1 0)
    (hB : B * (ε + Γ 0 0 + Γ 1 0) = (Γ 1 0 + ε / 2) * g 0 0 + (Γ 0 0 + ε / 2) * g 1 0)
    (i : Fin 2) :
    g i 0 - B - A * ((if i = 0 then ε / 2 else -ε / 2) + h i 0) -
        Γ i 0 * ((if i = 0 then A else -A) / Real.sqrt (1 + ‖fderiv ℝ (h i) 0‖ ^ 2)) = 0 := by
  have hh0 : h i 0 = 0 := (hg.1 i).1
  have hD0 : fderiv ℝ (h i) 0 = 0 := (hg.1 i).2.1.fderiv
  have hsq : Real.sqrt (1 + ‖fderiv ℝ (h i) 0‖ ^ 2) = 1 := by
    rw [hD0, norm_zero]
    norm_num
  rw [hh0, hsq, div_one, add_zero]
  refine (mul_eq_zero.1 ?_).resolve_left hden.ne'
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    linear_combination (-1 : ℝ) * hB + (-(ε / 2 + Γ 0 0)) * hA
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
    linear_combination (-1 : ℝ) * hB + (ε / 2 + Γ 1 0) * hA

/-- The slope bound `2 γ₀ |A| ≤ |g₀(0) − g₁(0)|`. -/
theorem section8E1_slope_le {d : ℕ} {R γ₀ Λ ε A : ℝ} {Γ g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : 0 < R) (hγ₀ : 0 < γ₀) (hΓ : s8FaceBonding R γ₀ Λ Γ) (hε : 0 < ε)
    (hA : A = (g 0 0 - g 1 0) / (ε + Γ 0 0 + Γ 1 0)) :
    0 < ε + Γ 0 0 + Γ 1 0 ∧ 2 * γ₀ * |A| ≤ |g 0 0 - g 1 0| := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  have hΓ0 := ((hΓ 0).1 0 h0).1
  have hΓ1 := ((hΓ 1).1 0 h0).1
  have hden : 2 * γ₀ ≤ ε + Γ 0 0 + Γ 1 0 := by linarith
  have hpos : 0 < ε + Γ 0 0 + Γ 1 0 := by linarith
  refine ⟨hpos, ?_⟩
  have hAD : |A| * (ε + Γ 0 0 + Γ 1 0) = |g 0 0 - g 1 0| := by
    rw [hA, abs_div, abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']
  calc 2 * γ₀ * |A| = |A| * (2 * γ₀) := by ring
    _ ≤ |A| * (ε + Γ 0 0 + Γ 1 0) := mul_le_mul_of_nonneg_left hden (abs_nonneg _)
    _ = |g 0 0 - g 1 0| := hAD

/-- The affine correction `A xₙ` is `O(r² |Δg(0)|)` on the `2r` patch. -/
theorem section8E1_vertical {d : ℕ} {R c₁ c₂ γ₀ ε r A Δ CA : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hg : section3_graph_geometry R c₁ c₂ h) (hc₂ : 0 < c₂) (hγ₀ : 0 < γ₀)
    (hε16 : ε ≤ 16 * r ^ 2) (hAΔ : 2 * γ₀ * |A| ≤ Δ)
    (hCA : (4 + 36 * c₂) / γ₀ ≤ CA)
    (hpt : ∀ t ∈ Metric.ball ξ (2 * r), t ∈ Metric.ball 0 R ∧ ‖t‖ ≤ 6 * r) (B : ℝ) :
    ∀ t ∈ Metric.ball ξ (2 * r), ∀ s : ℝ, |s| ≤ ε / 2 + |h 0 t| + |h 1 t| →
      |B - B + A * s| ≤ CA * r ^ 2 * Δ := by
  intro t ht s hs
  obtain ⟨htR, ht6⟩ := hpt t ht
  have hq0 := section3_graph_value_quadratic_bound hg hc₂ (i := 0) htR
  have hq1 := section3_graph_value_quadratic_bound hg hc₂ (i := 1) htR
  have ht36 : ‖t‖ ^ 2 ≤ 36 * r ^ 2 := by
    calc ‖t‖ ^ 2 ≤ (6 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg t) ht6 2
      _ = 36 * r ^ 2 := by ring
  have hs' : |s| ≤ (8 + 72 * c₂) * r ^ 2 := by nlinarith
  have hA0 : 0 ≤ |A| := abs_nonneg A
  have hΔ0 : 0 ≤ Δ := le_trans (by positivity) hAΔ
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hCA' : 4 + 36 * c₂ ≤ CA * γ₀ := by rwa [div_le_iff₀ hγ₀] at hCA
  rw [sub_self, zero_add, abs_mul]
  calc |A| * |s| ≤ |A| * ((8 + 72 * c₂) * r ^ 2) := mul_le_mul_of_nonneg_left hs' hA0
    _ = (4 + 36 * c₂) * r ^ 2 * (2 * |A|) := by ring
    _ ≤ (CA * γ₀) * r ^ 2 * (2 * |A|) := by gcongr
    _ = CA * r ^ 2 * (2 * γ₀ * |A|) := by ring
    _ ≤ CA * r ^ 2 * Δ := by
        have : 0 ≤ CA * r ^ 2 := mul_nonneg (le_trans (by positivity) hCA) hr2
        exact mul_le_mul_of_nonneg_left hAΔ this

end PaperFormalization.Internal

end
