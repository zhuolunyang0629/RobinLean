module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

set_option autoImplicit false

public section

open Set
open scoped ContDiff

namespace PaperFormalization.Internal

theorem section5_expanded_ode_of_flux :
  ∀ (d : ℕ), 1 ≤ d → ∀ (R ε γ : ℝ), 0 < R → 0 < ε → 0 < γ →
  ∀ V : ℝ → ℝ, ContDiffOn ℝ 2 V (Set.Ioo (-R) R) →
  (∀ r ∈ Set.Ioo 0 R,
    deriv (fun s : ℝ => s ^ (d - 1) * (ε + s ^ 2) * deriv V s) r =
      (2 / γ) * r ^ (d - 1) * V r) →
  ∀ r ∈ Set.Ioo 0 R,
    deriv (deriv V) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) * deriv V r -
      2 / (γ * (ε + r ^ 2)) * V r = 0 := by
  intro d hd R ε γ hR hε hγ V hV hflux r hr
  have hrI : r ∈ Ioo (-R) R := by
    have hRpos : 0 < R := lt_trans hr.1 hr.2
    exact ⟨lt_trans (neg_lt_zero.mpr hRpos) hr.1, hr.2⟩
  have hVreg : ContDiffOn ℝ 2 V (Ioo 0 R) := by
    apply hV.mono
    intro x hx
    have hRpos : 0 < R := lt_trans hx.1 hx.2
    exact ⟨lt_trans (neg_lt_zero.mpr hRpos) hx.1, hx.2⟩
  have hV' : DifferentiableAt ℝ V r := by
    apply (hVreg.differentiableOn (by norm_num : (2 : ℕ∞ω) ≠ 0)).differentiableAt
    exact isOpen_Ioo.mem_nhds hr
  have hVderivFull : ContDiffOn ℝ 1 (deriv V) (Ioo (-R) R) :=
    hV.deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hVderiv : ContDiffOn ℝ 1 (deriv V) (Ioo 0 R) := by
    apply hVderivFull.mono
    intro x hx
    have hRpos : 0 < R := lt_trans hx.1 hx.2
    exact ⟨lt_trans (neg_lt_zero.mpr hRpos) hx.1, hx.2⟩
  have hV'' : DifferentiableAt ℝ (deriv V) r := by
    apply (hVderiv.differentiableOn (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt
    exact isOpen_Ioo.mem_nhds hr
  let p : ℝ → ℝ := fun s => s ^ (d - 1)
  let q : ℝ → ℝ := fun s => ε + s ^ 2
  have hpDiff : DifferentiableAt ℝ p r := by fun_prop
  have hqDiff : DifferentiableAt ℝ q r := by fun_prop
  have hqderiv : deriv q r = 2 * r := by
    dsimp [q]
    rw [deriv_const_add, deriv_fun_pow differentiableAt_id 2]
    simp
  have hfluxDeriv : deriv (fun s : ℝ => p s * q s * deriv V s) r =
      (deriv (fun s : ℝ => s ^ (d - 1)) r * (ε + r ^ 2) +
        r ^ (d - 1) * deriv (fun s : ℝ => ε + s ^ 2) r) * deriv V r +
        (r ^ (d - 1) * (ε + r ^ 2)) * deriv (deriv V) r := by
    change deriv ((p * q) * deriv V) r = _
    rw [deriv_mul (hpDiff.mul hqDiff) hV'']
    rw [deriv_mul hpDiff hqDiff]
    dsimp [p, q]
  have hcoeff : deriv (fun s : ℝ => s ^ (d - 1)) r =
      r ^ (d - 1) * ((d : ℝ) - 1) / r := by
    rw [deriv_pow_field]
    by_cases hd1 : d = 1
    · subst d
      norm_num
    · have hd2 : 2 ≤ d := by omega
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]
        norm_num
      have hexp : d - 1 - 1 = d - 2 := by omega
      have hpow : d - 1 = (d - 2) + 1 := by omega
      rw [hcast, hexp]
      have hrpow : r ^ (d - 1) = r ^ (d - 2) * r := by
        rw [hpow, pow_succ]
      rw [hrpow]
      field_simp [ne_of_gt hr.1]
  have hqpos : 0 < ε + r ^ 2 := add_pos_of_pos_of_nonneg hε (sq_nonneg r)
  have hpqpos : 0 < r ^ (d - 1) * (ε + r ^ 2) :=
    mul_pos (pow_pos hr.1 _) hqpos
  have hode := hflux r hr
  have hfactor :
      (r ^ (d - 1) * ((d : ℝ) - 1) / r * (ε + r ^ 2) +
        r ^ (d - 1) * (2 * r)) * deriv V r +
        r ^ (d - 1) * (ε + r ^ 2) * deriv (deriv V) r =
      r ^ (d - 1) * (ε + r ^ 2) *
        (deriv (deriv V) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) * deriv V r -
          2 / (γ * (ε + r ^ 2)) * V r) +
        (2 / γ) * r ^ (d - 1) * V r := by
    field_simp [ne_of_gt hr.1, ne_of_gt hqpos, ne_of_gt hγ]
    ring
  rw [hfluxDeriv, hqderiv, hcoeff] at hode
  rw [hfactor] at hode
  have hz : r ^ (d - 1) * (ε + r ^ 2) *
      (deriv (deriv V) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) * deriv V r -
        2 / (γ * (ε + r ^ 2)) * V r) = 0 := by
    linarith
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hpqpos)

end PaperFormalization.Internal

end
