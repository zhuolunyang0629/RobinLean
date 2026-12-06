module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Section7MainSuperArith

Real arithmetic for the supercritical case (`γ > 1`) of Theorem 1.2: `0 < α < 1` for `γ > 1`, a small-`ε` threshold for a
positive power, the fibre-point lower bound `|v(x)| ≥ (c/2) ε^{α/2}` (from `|V(t)| ≥ c (ε/R²)^{α/2}` and
`|⟨b,t⟩| ≤ 4C√ε`), and the conversion to `ε^{(α−1)/2}` after division by `10√ε` (the two-leg path estimate). -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- `0 < α < 1` for the radial exponent at μ = 1 when `γ > 1` (`n ≥ 2`). -/
theorem section7_super_alpha_bounds (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (hγ : 1 < γ) :
    0 < (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2 ∧
    (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2 < 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hγ0 : 0 < γ := lt_trans one_pos hγ
  have h2γ : 0 < 2 / γ := div_pos two_pos hγ0
  have h2γ1 : 2 / γ < 2 := by rw [div_lt_iff₀ hγ0]; linarith
  constructor
  · have h : (n : ℝ) - 1 < Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ)) := by
      rw [Real.lt_sqrt (by linarith)]
      linarith
    linarith
  · have h : Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ)) < (n : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    linarith

/-- A small-`ε` threshold for a positive power: `ε^p ≤ a` for `0 < ε < a^{1/p}`. -/
theorem section7_super_small_rpow (a p : ℝ) (ha : 0 < a) (hp : 0 < p) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₂ → ε ^ p ≤ a := by
  refine ⟨a ^ p⁻¹, Real.rpow_pos_of_pos ha _, fun ε hε hlt => ?_⟩
  have h := Real.rpow_lt_rpow hε.le hlt hp
  rw [Real.rpow_inv_rpow ha.le hp.ne'] at h
  exact h.le

/-- `√ε = ε^{(1−α)/2} ε^{α/2}`. -/
theorem section7_super_sqrt_split (α ε : ℝ) (hε : 0 < ε) :
    Real.sqrt ε = ε ^ ((1 - α) / 2) * ε ^ (α / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hε]
  congr 1
  ring

/-- The fibre-point lower bound (supercritical case): `v(x) = V(t) + ⟨b,t⟩`, `|V(t)| ≥ c (ε/R²)^{α/2}`,
`|⟨b,t⟩| ≤ 4C√ε` and `ε^{(1−α)/2} ≤ c/(8C)` give `|v(x)| ≥ (c/2) ε^{α/2}`. -/
theorem section7_super_fibre_lower (α R C c ε Vt bt vx : ℝ) (hα : 0 < α) (hR : 0 < R)
    (hR1 : R ≤ 1) (hε : 0 < ε) (hc : 0 < c) (hC : 0 < C)
    (hsmall : ε ^ ((1 - α) / 2) ≤ c / (8 * C))
    (hV : c * (ε / R ^ 2) ^ (α / 2) ≤ |Vt|) (hb : |bt| ≤ C * (4 * Real.sqrt ε))
    (hv : vx = Vt + bt) :
    c / 2 * ε ^ (α / 2) ≤ |vx| := by
  have hR2 : R ^ 2 ≤ 1 := pow_le_one₀ hR.le hR1
  have hR2p : 0 < R ^ 2 := pow_pos hR 2
  have hεle : ε ≤ ε / R ^ 2 := by
    rw [le_div_iff₀ hR2p]
    nlinarith
  have hpow : ε ^ (α / 2) ≤ (ε / R ^ 2) ^ (α / 2) :=
    Real.rpow_le_rpow hε.le hεle (by linarith)
  have hA : 0 ≤ ε ^ (α / 2) := Real.rpow_nonneg hε.le _
  have hC0 : C ≠ 0 := hC.ne'
  have hb' : |bt| ≤ c / 2 * ε ^ (α / 2) := by
    rw [section7_super_sqrt_split α ε hε] at hb
    calc |bt| ≤ C * (4 * (ε ^ ((1 - α) / 2) * ε ^ (α / 2))) := hb
      _ ≤ C * (4 * (c / (8 * C) * ε ^ (α / 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall hA) (by norm_num)) hC.le
      _ = c / 2 * ε ^ (α / 2) * (C / C) := by ring
      _ = c / 2 * ε ^ (α / 2) := by rw [div_self hC0, mul_one]
  have htri : |Vt| ≤ |vx| + |bt| := by
    have e : Vt = vx + -bt := by rw [hv]; ring
    rw [e]
    exact (abs_add_le _ _).trans (le_of_eq (by rw [abs_neg]))
  have hcp := mul_le_mul_of_nonneg_left hpow hc.le
  linarith

/-- PATH conversion (SUPER): `(c/2) ε^{α/2} ≤ X` gives `ε^{(α−1)/2} / (20/c) ≤ X / (10√ε)`. -/
theorem section7_super_final (α c ε X : ℝ) (hε : 0 < ε)
    (hX : c / 2 * ε ^ (α / 2) ≤ X) :
    1 / (20 / c) * ε ^ ((α - 1) / 2) ≤ X / (10 * Real.sqrt ε) := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  rw [le_div_iff₀ (by positivity)]
  have e : ε ^ ((α - 1) / 2) * Real.sqrt ε = ε ^ (α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hε]
    congr 1
    ring
  calc 1 / (20 / c) * ε ^ ((α - 1) / 2) * (10 * Real.sqrt ε)
      = c / 2 * (ε ^ ((α - 1) / 2) * Real.sqrt ε) := by rw [one_div_div]; ring
    _ = c / 2 * ε ^ (α / 2) := by rw [e]
    _ ≤ X := hX

end PaperFormalization.Internal

end
