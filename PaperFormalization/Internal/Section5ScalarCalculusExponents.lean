module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Algebraic identities and thresholds for the Section 5 scalar exponents. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

theorem section5_exponents : ∀ (n : ℕ), 2 ≤ n → ∀ γ : ℝ, 0 < γ →
    let α := (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2
    let α₀ := (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / γ)) / 2
    0 < α₀ ∧ α₀ ≤ α ∧ 0 < α ∧
      α ^ 2 + ((n : ℝ) - 1) * α = (n : ℝ) - 2 + 2 / γ ∧
      α₀ ^ 2 + ((n : ℝ) - 1) * α₀ = 2 / γ ∧
      (α < 1 ↔ 1 < γ) ∧ (α = 1 ↔ γ = 1) ∧
      (α₀ < 1 ↔ 2 / (n : ℝ) < γ) ∧ (α₀ = 1 ↔ γ = 2 / (n : ℝ)) := by
  intro n hn γ hγ α α₀
  let b : ℝ := (n : ℝ) - 1
  let c : ℝ := (n : ℝ) - 2 + 2 / γ
  let c₀ : ℝ := 2 / γ
  let D : ℝ := b ^ 2 + 4 * c
  let D₀ : ℝ := b ^ 2 + 8 / γ
  change 0 < α₀ ∧ α₀ ≤ α ∧ 0 < α ∧
    α ^ 2 + b * α = c ∧ α₀ ^ 2 + b * α₀ = c₀ ∧
    (α < 1 ↔ 1 < γ) ∧ (α = 1 ↔ γ = 1) ∧
    (α₀ < 1 ↔ 2 / (n : ℝ) < γ) ∧ (α₀ = 1 ↔ γ = 2 / (n : ℝ))
  have hnR : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hc0 : 0 < c₀ := by dsimp [c₀]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hD₀ : 0 ≤ D₀ := by
    dsimp [D₀]
    positivity
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  have hroot₀ : b < Real.sqrt D₀ := by
    apply (Real.lt_sqrt hb0).2
    dsimp [D₀]
    have hfrac : 0 < 8 / γ := by positivity
    linarith
  have hroot : b < Real.sqrt D := by
    apply (Real.lt_sqrt hb0).2
    dsimp [D, c]
    have hterm : 0 < 4 * ((n : ℝ) - 2 + 2 / γ) := by positivity
    linarith
  have hα₀pos : 0 < α₀ := by
    dsimp [α₀]
    linarith
  have hαpos : 0 < α := by
    dsimp [α]
    linarith
  have hD₀le : D₀ ≤ D := by
    dsimp [D₀, D, c, c₀]
    ring_nf
    linarith [hnR]
  have hα₀le : α₀ ≤ α := by
    dsimp [α₀, α]
    have := Real.sqrt_le_sqrt hD₀le
    linarith
  have hα₀poly : α₀ ^ 2 + b * α₀ = c₀ := by
    dsimp [α₀]
    calc
      ((-b + Real.sqrt D₀) / 2) ^ 2 +
          b * ((-b + Real.sqrt D₀) / 2) =
            ((Real.sqrt D₀) ^ 2 - b ^ 2) / 4 := by ring
      _ = (D₀ - b ^ 2) / 4 := by rw [Real.sq_sqrt hD₀]
      _ = c₀ := by dsimp [D₀, c₀]; ring
  have hαpoly : α ^ 2 + b * α = c := by
    dsimp [α]
    calc
      ((-b + Real.sqrt D) / 2) ^ 2 +
          b * ((-b + Real.sqrt D) / 2) =
            ((Real.sqrt D) ^ 2 - b ^ 2) / 4 := by ring
      _ = (D - b ^ 2) / 4 := by rw [Real.sq_sqrt hD]
      _ = c := by dsimp [D]; ring
  have root_lt_one (x z : ℝ) (hx : 0 < x)
      (hpoly : x ^ 2 + b * x = z) : x < 1 ↔ z < b + 1 := by
    constructor
    · intro h
      have hfactor : 0 < (1 - x) * (1 + x + b) :=
        mul_pos (by linarith) (by positivity)
      linarith [hfactor, hpoly]
    · intro h
      by_contra hnot
      have hxle : 1 ≤ x := le_of_not_gt hnot
      have hfactor : 0 ≤ (x - 1) * (x + 1 + b) :=
        mul_nonneg (sub_nonneg.mpr hxle) (by positivity)
      linarith [hfactor, hpoly]
  have root_eq_one (x z : ℝ) (hx : 0 < x)
      (hpoly : x ^ 2 + b * x = z) : x = 1 ↔ z = b + 1 := by
    constructor
    · intro hx1
      rw [hx1] at hpoly
      linear_combination -hpoly
    · intro hz
      have hfactor : (x - 1) * (x + 1 + b) = 0 := by linear_combination hpoly + hz
      have hpositive : 0 < x + 1 + b := by positivity
      rcases mul_eq_zero.mp hfactor with hleft | hright
      · linarith
      · linarith
  have hc_lt : c < b + 1 ↔ 1 < γ := by
    constructor
    · intro h
      have hratio : 2 / γ < 2 := by
        dsimp [c, b] at h
        linarith
      have hmul : 2 < 2 * γ := (div_lt_iff₀ hγ).mp hratio
      linarith
    · intro h
      have hratio : 2 / γ < 2 :=
        (div_lt_iff₀ hγ).2 (by linarith)
      dsimp [c, b]
      linarith
  have hc_eq : c = b + 1 ↔ γ = 1 := by
    constructor
    · intro h
      have hratio : 2 / γ = 2 := by
        dsimp [c, b] at h
        linarith
      field_simp [hγ.ne'] at hratio
      linarith
    · intro h
      subst γ
      dsimp [c, b]
      norm_num
  have hc₀_lt : c₀ < b + 1 ↔ 2 / (n : ℝ) < γ := by
    constructor
    · intro h
      have hratio : 2 / γ < (n : ℝ) := by
        dsimp [c₀, b] at h
        linarith
      have hmul : 2 < (n : ℝ) * γ := (div_lt_iff₀ hγ).mp hratio
      exact (div_lt_iff₀ hnpos).2 (by linarith)
    · intro h
      have hmul : 2 < γ * (n : ℝ) := (div_lt_iff₀ hnpos).mp h
      have hratio : 2 / γ < (n : ℝ) :=
        (div_lt_iff₀ hγ).2 (by linarith)
      dsimp [c₀, b]
      linarith
  have hc₀_eq : c₀ = b + 1 ↔ γ = 2 / (n : ℝ) := by
    constructor
    · intro h
      have hratio : 2 / γ = (n : ℝ) := by
        dsimp [c₀, b] at h
        linarith
      field_simp [hγ.ne', hnpos.ne'] at hratio ⊢
      linarith
    · intro h
      have hratio : 2 / γ = (n : ℝ) := by
        have hmul : γ * (n : ℝ) = 2 := by
          have h' := h
          field_simp [hnpos.ne'] at h'
          linarith [h']
        field_simp [hγ.ne']
        linarith [hmul]
      dsimp [c₀, b]
      rw [hratio]
      ring
  exact ⟨hα₀pos, hα₀le, hαpos, hαpoly, hα₀poly,
    (root_lt_one α c hαpos hαpoly).trans hc_lt,
    (root_eq_one α c hαpos hαpoly).trans hc_eq,
    (root_lt_one α₀ c₀ hα₀pos hα₀poly).trans hc₀_lt,
    (root_eq_one α₀ c₀ hα₀pos hα₀poly).trans hc₀_eq⟩

end PaperFormalization.Internal
