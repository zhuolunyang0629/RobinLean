module

public import PaperFormalization.Internal.Section7MainProjStatements
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperFormalization.Internal.Section7MainProjComposeAux
public import PaperFormalization.Internal.Section7MainProjComposeBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.ByContra

/-! # The first-mode projection part 2: the very weak identity and `A, B` bounds for `V₁ = W/c²`

`A = a/(c²(ε+r²))`, `H = (ρ′A + (s₁/γ)ρ r/(ε+r²) + r^{n−2}((a−f)/r + g)/c²)/ρ`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Dividing the part-1 identity by `c²`. -/
theorem section7_proj_vw_identity_core (W D L R : ℝ → ℝ) (c2 : ℝ) (hc2 : c2 ≠ 0)
    (h1 : ∫ r in Ioo (0 : ℝ) 1, W r * D r = ∫ r in Ioo (0 : ℝ) 1, L r)
    (hLR : ∀ r ∈ Ioo (0 : ℝ) 1, L r / c2 = R r) :
    ∫ r in Ioo (0 : ℝ) 1, W r / c2 * D r = ∫ r in Ioo (0 : ℝ) 1, R r := by
  calc
    _ = ∫ r in Ioo (0 : ℝ) 1, W r * D r / c2 := by
      congr 1
      funext r
      ring
    _ = (∫ r in Ioo (0 : ℝ) 1, W r * D r) / c2 := integral_div _ _
    _ = (∫ r in Ioo (0 : ℝ) 1, L r) / c2 := by rw [h1]
    _ = ∫ r in Ioo (0 : ℝ) 1, L r / c2 := (integral_div _ _).symm
    _ = _ := setIntegral_congr_fun measurableSet_Ioo hLR

/-- The pointwise algebra of the identity. -/
theorem section7_proj_vw_point (n : ℕ) (ε γ c2 s₁ r a f g dρ ψ0 ψ1 : ℝ) (hε : 0 < ε)
    (hγ : 0 < γ) (hc2 : 0 < c2) (hr : 0 < r) :
    r ^ (n - 2) * (-(ψ1 * a) + ψ0 * ((a - f) / r + g)) / c2 =
      -(r ^ (n - 2) * (ε + r ^ 2) * (a / (c2 * (ε + r ^ 2))) * ψ1) -
        dρ * (a / (c2 * (ε + r ^ 2))) * ψ0 +
        r ^ (n - 2) * (ε + r ^ 2) * ((dρ * (a / (c2 * (ε + r ^ 2))) +
            s₁ / γ * (r ^ (n - 2) * (ε + r ^ 2)) * (r / (ε + r ^ 2)) +
            r ^ (n - 2) * ((a - f) / r + g) / c2) / (r ^ (n - 2) * (ε + r ^ 2))) * ψ0 -
        s₁ / γ * (r ^ (n - 2) * (ε + r ^ 2)) * (r / (ε + r ^ 2)) * ψ0 := by
  have hr0 : r ≠ 0 := hr.ne'
  have he : ε + r ^ 2 ≠ 0 := by positivity
  have hp : r ^ (n - 2) ≠ 0 := pow_ne_zero _ hr0
  have hc : c2 ≠ 0 := hc2.ne'
  have hg : γ ≠ 0 := hγ.ne'
  field_simp
  ring

/-- The `A, B` bounds at one radius. -/
theorem section7_proj_vw_bounds (n : ℕ) (hn : 2 ≤ n) (ε γ c2 C β s₁ r W a f g : ℝ) (hε : 0 < ε)
    (hγ : 0 < γ) (hc2 : 0 < c2) (hC : 0 ≤ C) (hr : 0 < r)
    (hW : |W| ≤ C) (ha : |a| ≤ C * r * (ε + r ^ 2)) (hf : |f| ≤ C * r * (ε + r ^ 2))
    (hg : |g + γ⁻¹ * r * (s₁ * c2)| ≤ C * (ε + r ^ 2) + C * r ^ (1 + β)) :
    |W / c2| ≤ ((n : ℝ) + 4) / c2 * C ∧
    |a / (c2 * (ε + r ^ 2))| ≤ ((n : ℝ) + 4) / c2 * C * r ∧
    |(deriv (fun r : ℝ => r ^ (n - 2) * (ε + r ^ 2)) r * (a / (c2 * (ε + r ^ 2))) +
        s₁ / γ * (r ^ (n - 2) * (ε + r ^ 2)) * (r / (ε + r ^ 2)) +
        r ^ (n - 2) * ((a - f) / r + g) / c2) / (r ^ (n - 2) * (ε + r ^ 2))| ≤
      ((n : ℝ) + 4) / c2 * C + ((n : ℝ) + 4) / c2 * C * r ^ (1 + β) / (ε + r ^ 2) := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he : 0 < ε + r ^ 2 := by positivity
  have hX : 0 ≤ C / c2 := div_nonneg hC hc2.le
  have hA : |a / (c2 * (ε + r ^ 2))| ≤ C * r / c2 := by
    rw [abs_div, abs_of_pos (mul_pos hc2 he), div_le_iff₀ (mul_pos hc2 he)]
    calc |a| ≤ C * r * (ε + r ^ 2) := ha
      _ = C * r / c2 * (c2 * (ε + r ^ 2)) := by field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hc2, div_le_iff₀ hc2]
    have : ((n : ℝ) + 4) / c2 * C * c2 = ((n : ℝ) + 4) * C := by field_simp
    rw [this]
    nlinarith
  · calc |a / (c2 * (ε + r ^ 2))| ≤ C * r / c2 := hA
      _ = 1 * (C / c2) * r := by ring
      _ ≤ ((n : ℝ) + 4) * (C / c2) * r := by
          apply mul_le_mul_of_nonneg_right _ hr.le
          apply mul_le_mul_of_nonneg_right _ hX
          linarith
      _ = ((n : ℝ) + 4) / c2 * C * r := by ring
  · have hH : (deriv (fun r : ℝ => r ^ (n - 2) * (ε + r ^ 2)) r * (a / (c2 * (ε + r ^ 2))) +
          s₁ / γ * (r ^ (n - 2) * (ε + r ^ 2)) * (r / (ε + r ^ 2)) +
          r ^ (n - 2) * ((a - f) / r + g) / c2) / (r ^ (n - 2) * (ε + r ^ 2)) =
        (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * (a / (c2 * (ε + r ^ 2))) +
          ((a - f) / r) / (c2 * (ε + r ^ 2)) +
          (g + γ⁻¹ * r * (s₁ * c2)) / (c2 * (ε + r ^ 2)) := by
      rw [section7_proj_deriv_rho n hn ε r hε hr]
      have hr0 : r ≠ 0 := hr.ne'
      have he' : ε + r ^ 2 ≠ 0 := he.ne'
      have hp : r ^ (n - 2) ≠ 0 := pow_ne_zero _ hr0
      have hc : c2 ≠ 0 := hc2.ne'
      have hg' : γ ≠ 0 := hγ.ne'
      field_simp
      ring
    rw [hH]
    exact section7_proj_H_bound (n : ℝ) r ε c2 C (r ^ (1 + β)) _ a f _ hN hr hε hc2 hC
      (Real.rpow_nonneg hr.le _) hA ha hf hg

end PaperFormalization.Internal

end
