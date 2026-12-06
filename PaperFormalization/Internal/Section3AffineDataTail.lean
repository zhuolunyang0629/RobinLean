module

public import PaperFormalization.Internal.Section3PlanStatementsD
import PaperFormalization.Internal.Section3AffineDataArith
import PaperFormalization.Internal.Section3AffineDataAux
import PaperFormalization.Internal.Section3AffineDataRescale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Section 3 normalized affine data: clauses 5–7

Rescaled sup + β-seminorm of the normalized data on `B(0, 2)`, and the centre/origin comparisons,
first with real Hölder constants and then in the frozen `ℝ≥0∞` form. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- Clauses 5–7 in real form, given real β-Hölder constants `a₀, a₁` of `g₀, g₁` on `S`. -/
theorem section3_affine_data_real {d : ℕ} {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {R c₁ c₂ KA C₅ C ε γ A₀ B₀ r a₀ a₁ : ℝ}
    {h g gt : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hR : 0 < R) (hc₂ : 0 < c₂) (hKA0 : 0 ≤ KA)
    (hC₅ : C₅ = 3 + 6 * c₂ * KA * (1 + 2 * R)) (hC₅C : C₅ ≤ C) (hC₆C : 1 + 2 * R ≤ C)
    (hC₇C : 2 ≤ C) (hg : section3_graph_geometry R c₁ c₂ h) (hγ : 0 ≤ γ)
    (hrpos : 0 < r) (hξr : ‖ξ‖ ≤ 4 * r) (hrR : r ≤ R / 2)
    (hsubR : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R) (hsubS : Metric.ball ξ (2 * r) ⊆ S)
    (h0S : (0 : EuclideanSpace ℝ (Fin d)) ∈ S)
    (hLA : (1 + γ) * |A₀| ≤ KA * |g 0 ξ - g 1 ξ|)
    (hgt : ∀ i t, gt i t = g i t - B₀ - A₀ * ((if i = 0 then ε / 2 else -ε / 2) + h i t) -
        γ * ((if i = 0 then A₀ else -A₀) / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)))
    (hzero : ∀ i, gt i ξ = 0) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hpair0 : ∀ x ∈ S, ∀ y ∈ S, |g 0 x - g 0 y| ≤ a₀ * ‖x - y‖ ^ (β : ℝ))
    (hpair1 : ∀ x ∈ S, ∀ y ∈ S, |g 1 x - g 1 y| ≤ a₁ * ‖x - y‖ ^ (β : ℝ)) :
    (∀ i, section3SupNorm (Metric.ball 0 2) (fun z => gt i (ξ + r • z)) +
        section3HolderSeminorm β (Metric.ball 0 2) (fun z => gt i (ξ + r • z)) ≤
      ENNReal.ofReal (C * (r ^ (β : ℝ) * (a₀ + a₁) + r * |g 0 0 - g 1 0|))) ∧
    r * |g 0 ξ - g 1 ξ| ≤ C * (r * |g 0 0 - g 1 0| + r ^ (β : ℝ) * (a₀ + a₁)) ∧
    |(g 0 ξ + g 1 ξ) / 2 - (g 0 0 + g 1 0) / 2| ≤ C * (r ^ (β : ℝ) * (a₀ + a₁)) := by
  have hρ0 : 0 < r ^ (β : ℝ) := Real.rpow_pos_of_pos hrpos _
  have hξS : ξ ∈ S := hsubS (Metric.mem_ball_self (by positivity))
  have hξβ : ‖ξ‖ ^ (β : ℝ) ≤ 4 * r ^ (β : ℝ) :=
    (Real.rpow_le_rpow (norm_nonneg _) hξr β.2).trans
      (section3_mul_rpow_le (by norm_num) hrpos.le β.2 (by exact_mod_cast hβ1.le))
  have hc0 : |g 0 ξ - g 0 0| ≤ a₀ * (4 * r ^ (β : ℝ)) := by
    have := hpair0 ξ hξS 0 h0S
    rw [sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hξβ ha₀)
  have hc1 : |g 1 ξ - g 1 0| ≤ a₁ * (4 * r ^ (β : ℝ)) := by
    have := hpair1 ξ hξS 0 h0S
    rw [sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hξβ ha₁)
  obtain ⟨hrΔ, hmid⟩ := section3_affine_data_origin_arith hc0 hc1 hrpos hrR hρ0.le ha₀ ha₁
  have hrβGr : 0 ≤ r ^ (β : ℝ) * (a₀ + a₁) := by positivity
  have hJr : 0 ≤ r * |g 0 0 - g 1 0| := by positivity
  have hsel : ∀ i : Fin 2, ∃ a : ℝ, 0 ≤ a ∧ a ≤ a₀ + a₁ ∧
      ∀ x ∈ S, ∀ y ∈ S, |g i x - g i y| ≤ a * ‖x - y‖ ^ (β : ℝ) :=
    Fin.forall_fin_two.2 ⟨⟨a₀, ha₀, by linarith only [ha₁], hpair0⟩,
      ⟨a₁, ha₁, by linarith only [ha₀], hpair1⟩⟩
  refine ⟨fun i => ?_, ?_, ?_⟩
  · obtain ⟨a, ha, haG, hpair⟩ := hsel i
    exact (section3_affine_data_rescaled_le hg hc₂ β hβ0 hβ1.le g ε γ A₀ B₀ hγ ξ r
      hrpos S hsubR hsubS i a ha hpair (gt i) (hgt i) (hzero i)).trans
      (ENNReal.ofReal_le_ofReal (section3_affine_data_holder_arith haG hρ0.le hrpos.le
        hc₂.le hKA0 hR.le ha₀ ha₁ (abs_nonneg _) hLA hrΔ hC₅ hC₅C))
  · have hRJ : 0 ≤ R * (r * |g 0 0 - g 1 0|) := mul_nonneg hR.le hJr
    calc r * |g 0 ξ - g 1 ξ| ≤ r * |g 0 0 - g 1 0| + 2 * R * (r ^ (β : ℝ) * (a₀ + a₁)) := hrΔ
      _ ≤ (1 + 2 * R) * (r * |g 0 0 - g 1 0| + r ^ (β : ℝ) * (a₀ + a₁)) := by
          linarith only [hRJ, hrβGr]
      _ ≤ C * (r * |g 0 0 - g 1 0| + r ^ (β : ℝ) * (a₀ + a₁)) :=
          mul_le_mul_of_nonneg_right hC₆C (add_nonneg hJr hrβGr)
  · exact hmid.trans (mul_le_mul_of_nonneg_right hC₇C hrβGr)

/-- `ofReal (C (ρ a + j)) = ofReal C (ofReal ρ ofReal a + ofReal j)` for nonnegative reals. -/
theorem section3_ofReal_mul_add_eq {C ρ a j : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (ha : 0 ≤ a)
    (hj : 0 ≤ j) :
    ENNReal.ofReal (C * (ρ * a + j)) =
      ENNReal.ofReal C * (ENNReal.ofReal ρ * ENNReal.ofReal a + ENNReal.ofReal j) := by
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (mul_nonneg hρ ha) hj, ENNReal.ofReal_mul hρ]

/-- `ofReal (C (j + ρ a)) = ofReal C (ofReal j + ofReal ρ ofReal a)` for nonnegative reals. -/
theorem section3_ofReal_mul_add_eq' {C ρ a j : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (ha : 0 ≤ a)
    (hj : 0 ≤ j) :
    ENNReal.ofReal (C * (j + ρ * a)) =
      ENNReal.ofReal C * (ENNReal.ofReal j + ENNReal.ofReal ρ * ENNReal.ofReal a) := by
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add hj (mul_nonneg hρ ha), ENNReal.ofReal_mul hρ]

/-- `ofReal (C (ρ a)) = ofReal C (ofReal ρ ofReal a)` for nonnegative `C, ρ`. -/
theorem section3_ofReal_mul_mul_eq {C ρ a : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) :
    ENNReal.ofReal (C * (ρ * a)) =
      ENNReal.ofReal C * (ENNReal.ofReal ρ * ENNReal.ofReal a) := by
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hρ]

/-- Clauses 5–7 are trivial when the Hölder seminorm sum `G` is infinite. -/
theorem section3_affine_data_top {G J Y Z : ℝ≥0∞} {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (hG : G = ⊤) (X : Fin 2 → ℝ≥0∞) :
    (∀ i, X i ≤ ENNReal.ofReal C * (ENNReal.ofReal ρ * G + J)) ∧
      Y ≤ ENNReal.ofReal C * (J + ENNReal.ofReal ρ * G) ∧
      Z ≤ ENNReal.ofReal C * (ENNReal.ofReal ρ * G) := by
  have hCpos : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.2 hC).ne'
  have hρpos : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.2 hρ).ne'
  rw [hG, ENNReal.mul_top hρpos, top_add, add_top, ENNReal.mul_top hCpos]
  exact ⟨fun _ => le_top, le_top, le_top⟩

/-- Clauses 5–7 (frozen `ℝ≥0∞` form). -/
theorem section3_affine_data_tail {d : ℕ} {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {R c₁ c₂ KA C₅ C ε γ A₀ B₀ r m : ℝ}
    {h g gt : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} {G J : ℝ≥0∞}
    (hR : 0 < R) (hc₂ : 0 < c₂) (hKA0 : 0 ≤ KA) (hC0 : 0 < C)
    (hC₅ : C₅ = 3 + 6 * c₂ * KA * (1 + 2 * R)) (hC₅C : C₅ ≤ C) (hC₆C : 1 + 2 * R ≤ C)
    (hC₇C : 2 ≤ C) (hg : section3_graph_geometry R c₁ c₂ h) (hγ : 0 ≤ γ)
    (hrpos : 0 < r) (hξr : ‖ξ‖ ≤ 4 * r) (hrR : r ≤ R / 2)
    (hsubR : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R) (hsubS : Metric.ball ξ (2 * r) ⊆ S)
    (h0S : (0 : EuclideanSpace ℝ (Fin d)) ∈ S)
    (hLA : (1 + γ) * |A₀| ≤ KA * |g 0 ξ - g 1 ξ|)
    (hgt : ∀ i t, gt i t = g i t - B₀ - A₀ * ((if i = 0 then ε / 2 else -ε / 2) + h i t) -
        γ * ((if i = 0 then A₀ else -A₀) / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)))
    (hzero : ∀ i, gt i ξ = 0)
    (hG : G = section3HolderSeminorm β S (g 0) + section3HolderSeminorm β S (g 1))
    (hJ : J = ENNReal.ofReal (r * |g 0 0 - g 1 0|)) (hm : m = (g 0 ξ + g 1 ξ) / 2) :
    (∀ i, section3SupNorm (Metric.ball 0 2) (fun z => gt i (ξ + r • z)) +
        section3HolderSeminorm β (Metric.ball 0 2) (fun z => gt i (ξ + r • z)) ≤
      ENNReal.ofReal C * (ENNReal.ofReal (r ^ (β : ℝ)) * G + J)) ∧
    ENNReal.ofReal (r * |g 0 ξ - g 1 ξ|) ≤
      ENNReal.ofReal C * (J + ENNReal.ofReal (r ^ (β : ℝ)) * G) ∧
    ENNReal.ofReal |m - (g 0 0 + g 1 0) / 2| ≤
      ENNReal.ofReal C * (ENNReal.ofReal (r ^ (β : ℝ)) * G) := by
  have hρ0 : 0 < r ^ (β : ℝ) := Real.rpow_pos_of_pos hrpos _
  by_cases hGtop : G = ⊤
  · exact section3_affine_data_top hC0 hρ0 hGtop _
  rw [hG] at hGtop
  obtain ⟨hG0, hG1⟩ := ENNReal.add_ne_top.1 hGtop
  obtain ⟨a₀, ha₀, ha₀eq⟩ : ∃ a : ℝ, 0 ≤ a ∧ section3HolderSeminorm β S (g 0) = ENNReal.ofReal a :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hG0).symm⟩
  obtain ⟨a₁, ha₁, ha₁eq⟩ : ∃ a : ℝ, 0 ≤ a ∧ section3HolderSeminorm β S (g 1) = ENNReal.ofReal a :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hG1).symm⟩
  have hGeq : G = ENNReal.ofReal (a₀ + a₁) := by
    rw [hG, ha₀eq, ha₁eq, ENNReal.ofReal_add ha₀ ha₁]
  obtain ⟨h5, h6, h7⟩ := section3_affine_data_real hβ0 hβ1 hR hc₂ hKA0 hC₅ hC₅C hC₆C hC₇C hg hγ
    hrpos hξr hrR hsubR hsubS h0S hLA hgt hzero ha₀ ha₁
    (section3_holder_pairs_of_le β S (g 0) a₀ ha₀ ha₀eq.le)
    (section3_holder_pairs_of_le β S (g 1) a₁ ha₁ ha₁eq.le)
  have ha : 0 ≤ a₀ + a₁ := add_nonneg ha₀ ha₁
  have hJr : 0 ≤ r * |g 0 0 - g 1 0| := by positivity
  rw [hGeq, hJ, hm]
  refine ⟨fun i => (h5 i).trans (section3_ofReal_mul_add_eq hC0.le hρ0.le ha hJr).le, ?_, ?_⟩
  · exact (ENNReal.ofReal_le_ofReal h6).trans
      (section3_ofReal_mul_add_eq' hC0.le hρ0.le ha hJr).le
  · exact (ENNReal.ofReal_le_ofReal h7).trans (section3_ofReal_mul_mul_eq hC0.le hρ0.le).le

end PaperFormalization.Internal
