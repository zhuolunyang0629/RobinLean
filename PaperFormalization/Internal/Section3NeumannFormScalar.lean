module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! Section 3 Neumann form, coefficient bounds: real-arithmetic bounds for the vertical coefficients
`r (χ₀ ŝ₀ - χ₁ ŝ₁)`, `r (χ₀ ŝ₀ ĝ₀ - χ₁ ŝ₁ ĝ₁)` and the constant bookkeeping. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

open PaperFormalization

section NFScalar

theorem section3NF_sqrt_sub_le (a b : ℝ) :
    |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| ≤ |a - b| := by
  have hA := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + a ^ 2 by positivity)
  have hB := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + b ^ 2 by positivity)
  have hA0 := Real.sqrt_nonneg (1 + a ^ 2)
  have hB0 := Real.sqrt_nonneg (1 + b ^ 2)
  have ha : |a| ≤ Real.sqrt (1 + a ^ 2) :=
    Real.abs_le_sqrt (by nlinarith)
  have hb : |b| ≤ Real.sqrt (1 + b ^ 2) :=
    Real.abs_le_sqrt (by nlinarith)
  have hpos : 0 < Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2) := by
    have : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
    linarith
  have hkey : |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| *
      (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) = |a - b| * |a + b| := by
    rw [← abs_of_pos hpos, ← abs_mul, ← abs_mul]
    congr 1
    linear_combination hA - hB
  have hab : |a + b| ≤ Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2) :=
    (abs_add_le a b).trans (add_le_add ha hb)
  by_contra hcon
  rw [not_le] at hcon
  have := mul_lt_mul_of_pos_right hcon hpos
  nlinarith [abs_nonneg (a - b), abs_nonneg (a + b)]

theorem section3NF_le_mul_rpow {x X β : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (hX : 1 ≤ X)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) : x ≤ X * x ^ β := by
  rcases le_total x 1 with h | h
  · have h1 : x ^ (1 : ℝ) ≤ x ^ β := Real.rpow_le_rpow_of_exponent_ge' hx h hβ0.le hβ1
    rw [Real.rpow_one] at h1
    have h2 : 0 ≤ x ^ β := Real.rpow_nonneg hx β
    nlinarith
  · have h1 : 1 ≤ x ^ β := Real.one_le_rpow h hβ0.le
    nlinarith

/-- Pointwise difference bound for `r q`, `q = λ s₀ - (1 - λ) s₁`. -/
theorem section3NF_q_sub_le {r σ Ls d lz ly s0z s0y s1z s1y : ℝ} (hr : 0 < r) (hd : 0 ≤ d)
    (hly : 0 ≤ ly ∧ ly ≤ 1) (hl : |lz - ly| ≤ d / (2 * r))
    (hs0 : 0 ≤ s0z ∧ s0z ≤ σ) (hs1 : 0 ≤ s1z ∧ s1z ≤ σ)
    (hd0 : |s0z - s0y| ≤ Ls * r * d) (hd1 : |s1z - s1y| ≤ Ls * r * d) :
    |r * (lz * s0z - (1 - lz) * s1z) - r * (ly * s0y - (1 - ly) * s1y)| ≤
      (σ + Ls * r ^ 2) * d := by
  have e : r * (lz * s0z - (1 - lz) * s1z) - r * (ly * s0y - (1 - ly) * s1y) =
      r * (lz - ly) * (s0z + s1z) + r * ly * (s0z - s0y) - r * (1 - ly) * (s1z - s1y) := by
    ring
  have t1 : |r * (lz - ly) * (s0z + s1z)| ≤ σ * d := by
    rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_nonneg (by linarith : 0 ≤ s0z + s1z)]
    have : r * |lz - ly| ≤ d / 2 := by
      calc r * |lz - ly| ≤ r * (d / (2 * r)) := mul_le_mul_of_nonneg_left hl hr.le
        _ = d / 2 := by field_simp
    nlinarith [abs_nonneg (lz - ly)]
  have t2 : |r * ly * (s0z - s0y)| ≤ r * ly * (Ls * r * d) := by
    rw [abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ r * ly)]
    exact mul_le_mul_of_nonneg_left hd0 (by nlinarith)
  have t3 : |r * (1 - ly) * (s1z - s1y)| ≤ r * (1 - ly) * (Ls * r * d) := by
    rw [abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ r * (1 - ly))]
    exact mul_le_mul_of_nonneg_left hd1 (by nlinarith)
  rw [e]
  calc _ ≤ |r * (lz - ly) * (s0z + s1z)| + |r * ly * (s0z - s0y)| +
        |r * (1 - ly) * (s1z - s1y)| := by
        have a1 := abs_sub (r * (lz - ly) * (s0z + s1z) + r * ly * (s0z - s0y))
          (r * (1 - ly) * (s1z - s1y))
        have a2 := abs_add_le (r * (lz - ly) * (s0z + s1z)) (r * ly * (s0z - s0y))
        linarith
    _ ≤ σ * d + r * ly * (Ls * r * d) + r * (1 - ly) * (Ls * r * d) := by linarith
    _ = (σ + Ls * r ^ 2) * d := by ring

/-- Pointwise bound for `r q`. -/
theorem section3NF_q_abs_le {r σ l s0 s1 : ℝ} (hr : 0 < r) (hl : 0 ≤ l ∧ l ≤ 1)
    (hs0 : 0 ≤ s0 ∧ s0 ≤ σ) (hs1 : 0 ≤ s1 ∧ s1 ≤ σ) :
    |r * (l * s0 - (1 - l) * s1)| ≤ r * σ := by
  rw [abs_mul, abs_of_pos hr]
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [abs_le]
  constructor <;> nlinarith

/-- Pointwise difference bound for `r p`, `p = λ s₀ g₀ - (1 - λ) s₁ g₁`. -/
theorem section3NF_p_sub_le {r σ Ls d e S0 S1 H0 H1 lz ly s0z s0y s1z s1y g0z g0y g1z g1y : ℝ}
    (hr : 0 < r) (hd : 0 ≤ d)
    (hly : 0 ≤ ly ∧ ly ≤ 1) (hl : |lz - ly| ≤ d / (2 * r))
    (hs0 : 0 ≤ s0z ∧ s0z ≤ σ) (hs1 : 0 ≤ s1z ∧ s1z ≤ σ)
    (hs0' : 0 ≤ s0y ∧ s0y ≤ σ) (hs1' : 0 ≤ s1y ∧ s1y ≤ σ)
    (hd0 : |s0z - s0y| ≤ Ls * r * d) (hd1 : |s1z - s1y| ≤ Ls * r * d)
    (hg0 : |g0z| ≤ S0) (hg1 : |g1z| ≤ S1)
    (hh0 : |g0z - g0y| ≤ H0 * e) (hh1 : |g1z - g1y| ≤ H1 * e) :
    |r * (lz * s0z * g0z - (1 - lz) * s1z * g1z) -
        r * (ly * s0y * g0y - (1 - ly) * s1y * g1y)| ≤
      (σ / 2 + Ls * r ^ 2) * (S0 + S1) * d + r * σ * (H0 + H1) * e := by
  have e1 : r * (lz * s0z * g0z - (1 - lz) * s1z * g1z) -
        r * (ly * s0y * g0y - (1 - ly) * s1y * g1y) =
      r * (lz - ly) * (s0z * g0z + s1z * g1z) + r * ly * (s0z - s0y) * g0z +
        r * ly * s0y * (g0z - g0y) - r * (1 - ly) * (s1z - s1y) * g1z -
        r * (1 - ly) * s1y * (g1z - g1y) := by ring
  have hS0 : 0 ≤ S0 := (abs_nonneg _).trans hg0
  have hS1 : 0 ≤ S1 := (abs_nonneg _).trans hg1
  have hx0 : 0 ≤ Ls * r * d := (abs_nonneg _).trans hd0
  have hσ : 0 ≤ σ := hs0.1.trans hs0.2
  have hrl : r * |lz - ly| ≤ d / 2 := by
    calc r * |lz - ly| ≤ r * (d / (2 * r)) := mul_le_mul_of_nonneg_left hl hr.le
      _ = d / 2 := by field_simp
  have hsg : |s0z * g0z + s1z * g1z| ≤ σ * (S0 + S1) := by
    have a1 := abs_add_le (s0z * g0z) (s1z * g1z)
    rw [abs_mul, abs_mul, abs_of_nonneg hs0.1, abs_of_nonneg hs1.1] at a1
    have a2 := mul_le_mul hs0.2 hg0 (abs_nonneg _) hσ
    have a3 := mul_le_mul hs1.2 hg1 (abs_nonneg _) hσ
    nlinarith
  have t1 : |r * (lz - ly) * (s0z * g0z + s1z * g1z)| ≤ d / 2 * (σ * (S0 + S1)) := by
    rw [abs_mul, abs_mul, abs_of_pos hr]
    exact mul_le_mul hrl hsg (abs_nonneg _) (by positivity)
  have hly0 : 0 ≤ r * ly := mul_nonneg hr.le hly.1
  have hly1 : 0 ≤ r * (1 - ly) := mul_nonneg hr.le (by linarith [hly.2])
  have hrly : r * ly ≤ r := by
    have := mul_le_mul_of_nonneg_left hly.2 hr.le
    linarith
  have hrly' : r * (1 - ly) ≤ r := by
    have := mul_le_mul_of_nonneg_left (by linarith [hly.1] : 1 - ly ≤ 1) hr.le
    linarith
  have t2 : |r * ly * (s0z - s0y) * g0z| ≤ r * (Ls * r * d) * S0 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hly0]
    exact mul_le_mul (mul_le_mul hrly hd0 (abs_nonneg _) hr.le) hg0 (abs_nonneg _)
      (mul_nonneg hr.le hx0)
  have t3 : |r * ly * s0y * (g0z - g0y)| ≤ r * σ * (H0 * e) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hly0 hs0'.1)]
    exact mul_le_mul (mul_le_mul hrly hs0'.2 hs0'.1 hr.le) hh0 (abs_nonneg _)
      (mul_nonneg hr.le hσ)
  have t4 : |r * (1 - ly) * (s1z - s1y) * g1z| ≤ r * (Ls * r * d) * S1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hly1]
    exact mul_le_mul (mul_le_mul hrly' hd1 (abs_nonneg _) hr.le) hg1 (abs_nonneg _)
      (mul_nonneg hr.le hx0)
  have t5 : |r * (1 - ly) * s1y * (g1z - g1y)| ≤ r * σ * (H1 * e) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hly1 hs1'.1)]
    exact mul_le_mul (mul_le_mul hrly' hs1'.2 hs1'.1 hr.le) hh1 (abs_nonneg _)
      (mul_nonneg hr.le hσ)
  rw [e1]
  have habs : ∀ a b c d' f : ℝ, |a + b + c - d' - f| ≤ |a| + |b| + |c| + |d'| + |f| := by
    intro a b c d' f
    have := abs_sub (a + b + c - d') f
    have := abs_sub (a + b + c) d'
    have := abs_add_le (a + b) c
    have := abs_add_le a b
    linarith
  refine (habs _ _ _ _ _).trans ?_
  linarith [t1, t2, t3, t4, t5]

/-- Pointwise bound for `r p`. -/
theorem section3NF_p_abs_le {r σ l s0 s1 g0 g1 S0 S1 : ℝ} (hr : 0 < r)
    (hl : 0 ≤ l ∧ l ≤ 1) (hs0 : 0 ≤ s0 ∧ s0 ≤ σ) (hs1 : 0 ≤ s1 ∧ s1 ≤ σ)
    (hg0 : |g0| ≤ S0) (hg1 : |g1| ≤ S1) :
    |r * (l * s0 * g0 - (1 - l) * s1 * g1)| ≤ r * σ * (S0 + S1) := by
  have hσ : 0 ≤ σ := hs0.1.trans hs0.2
  have a1 := abs_sub (l * s0 * g0) ((1 - l) * s1 * g1)
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hl.1,
    abs_of_nonneg (by linarith [hl.2] : (0 : ℝ) ≤ 1 - l), abs_of_nonneg hs0.1,
    abs_of_nonneg hs1.1] at a1
  have h0 : l * s0 * |g0| ≤ σ * S0 := by
    have := mul_le_mul (mul_le_mul hl.2 hs0.2 hs0.1 zero_le_one) hg0 (abs_nonneg _)
      (by linarith)
    linarith
  have h1 : (1 - l) * s1 * |g1| ≤ σ * S1 := by
    have := mul_le_mul (mul_le_mul (by linarith [hl.1] : 1 - l ≤ 1) hs1.2 hs1.1 zero_le_one) hg1
      (abs_nonneg _) (by linarith)
    linarith
  rw [abs_mul, abs_of_pos hr]
  have hb : |l * s0 * g0 - (1 - l) * s1 * g1| ≤ σ * (S0 + S1) := by linarith
  calc r * |l * s0 * g0 - (1 - l) * s1 * g1| ≤ r * (σ * (S0 + S1)) :=
        mul_le_mul_of_nonneg_left hb hr.le
    _ = r * σ * (S0 + S1) := by ring

end NFScalar

section NFArith

theorem section3NF_arith_lin {x c K S0 S1 H0 H1 : ℝ} (hS0 : 0 ≤ S0) (hS1 : 0 ≤ S1)
    (hH0 : 0 ≤ H0) (hH1 : 0 ≤ H1) (hx : x ≤ c * (S0 + S1)) (hc : c ≤ K) (hK : 0 ≤ K) :
    x ≤ K * (S0 + H0 + (S1 + H1)) := by
  calc x ≤ c * (S0 + S1) := hx
    _ ≤ K * (S0 + S1) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ K * (S0 + H0 + (S1 + H1)) := mul_le_mul_of_nonneg_left (by linarith) hK

theorem section3NF_arith_holder {γi γ₀i r R c₂ S0 S1 H0 H1 d e : ℝ} (hγ : 0 ≤ γi)
    (hγi : γi ≤ γ₀i) (hr : 0 ≤ r) (hrR : r ≤ R / 2) (hc₂ : 0 ≤ c₂) (hS0 : 0 ≤ S0)
    (hS1 : 0 ≤ S1) (hH0 : 0 ≤ H0) (hH1 : 0 ≤ H1) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hdX : d ≤ (4 + R) * e) :
    γi * (((1 + c₂) / 2 + c₂ * r ^ 2) * (S0 + S1) * d + r * (1 + c₂) * (H0 + H1) * e) ≤
      γ₀i * (((1 + c₂) / 2 + c₂ * (R / 2) ^ 2) * (4 + R) + R / 2 * (1 + c₂)) *
        (S0 + H0 + (S1 + H1)) * e := by
  have hR : 0 ≤ R := by linarith
  have hr2 : r ^ 2 ≤ (R / 2) ^ 2 := pow_le_pow_left₀ hr hrR 2
  have h1 : ((1 + c₂) / 2 + c₂ * r ^ 2) * (S0 + S1) * d ≤
      ((1 + c₂) / 2 + c₂ * (R / 2) ^ 2) * (S0 + S1) * ((4 + R) * e) := by
    gcongr
  have h2 : r * (1 + c₂) * (H0 + H1) * e ≤ R / 2 * (1 + c₂) * (H0 + H1) * e := by
    gcongr
  have h3 : ((1 + c₂) / 2 + c₂ * (R / 2) ^ 2) * (S0 + S1) * ((4 + R) * e) +
      R / 2 * (1 + c₂) * (H0 + H1) * e ≤
      (((1 + c₂) / 2 + c₂ * (R / 2) ^ 2) * (4 + R) + R / 2 * (1 + c₂)) *
        (S0 + H0 + (S1 + H1)) * e := by
    have ha : 0 ≤ ((1 + c₂) / 2 + c₂ * (R / 2) ^ 2) * (4 + R) * e := by positivity
    have hb : 0 ≤ R / 2 * (1 + c₂) * e := by positivity
    nlinarith
  have hsum : 0 ≤ ((1 + c₂) / 2 + c₂ * r ^ 2) * (S0 + S1) * d +
      r * (1 + c₂) * (H0 + H1) * e := by positivity
  calc γi * (((1 + c₂) / 2 + c₂ * r ^ 2) * (S0 + S1) * d + r * (1 + c₂) * (H0 + H1) * e)
      ≤ γ₀i * (((1 + c₂) / 2 + c₂ * r ^ 2) * (S0 + S1) * d +
          r * (1 + c₂) * (H0 + H1) * e) := mul_le_mul_of_nonneg_right hγi hsum
    _ ≤ γ₀i * ((((1 + c₂) / 2 + c₂ * (R / 2) ^ 2) * (4 + R) + R / 2 * (1 + c₂)) *
        (S0 + H0 + (S1 + H1)) * e) :=
        mul_le_mul_of_nonneg_left (by linarith) (hγ.trans hγi)
    _ = _ := by ring

end NFArith

end PaperFormalization.Internal
