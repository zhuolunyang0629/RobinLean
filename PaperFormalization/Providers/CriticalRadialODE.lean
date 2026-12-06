module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import PaperFormalization.Internal.ODEUniqueness
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The normalized critical radial solution

The literal identity satisfies the critical equation. The positive zeroth-order
coefficient and the generic interval comparison theorem give uniqueness in the
continuous/smooth solution class, including dimension two.
-/

set_option autoImplicit false

open scoped ContDiff

public section

namespace PaperFormalization.Providers

theorem critical_radial_ode_result
    (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    let L : (ℝ → ℝ) → ℝ → ℝ := fun f r =>
      deriv (deriv f) r +
        (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv f r -
        (((n : ℝ) - 2) / r ^ 2 + 2 * (1 / (ε + r ^ 2))) * f r
    let h : ℝ → ℝ := fun r => r
    ContinuousOn h (Set.Icc 0 (1 / 2 : ℝ)) ∧
    ContDiffOn ℝ ∞ h (Set.Ioc 0 (1 / 2 : ℝ)) ∧
    (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ), L h r = 0) ∧
    h 0 = 0 ∧
    h (1 / 2) = 1 / 2 ∧
    (∀ k : ℝ → ℝ,
      ContinuousOn k (Set.Icc 0 (1 / 2 : ℝ)) →
      ContDiffOn ℝ ∞ k (Set.Ioc 0 (1 / 2 : ℝ)) →
      (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ), L k r = 0) →
      k 0 = 0 →
      k (1 / 2) = 1 / 2 →
      Set.EqOn k h (Set.Icc 0 (1 / 2 : ℝ))) := by
  dsimp only
  have hode : ∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ),
      deriv (deriv (fun t : ℝ => t)) r +
        (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) *
          deriv (fun t : ℝ => t) r -
        (((n : ℝ) - 2) / r ^ 2 + 2 * (1 / (ε + r ^ 2))) * r = 0 := by
    intro r hr
    have hradial : ((n : ℝ) - 2) / r ^ 2 * r = ((n : ℝ) - 2) / r := by
      rw [pow_two, div_mul_eq_mul_div₀, mul_div_mul_right _ _ hr.1.ne']
    simp only [deriv_id'', deriv_const, zero_add, mul_one, add_mul]
    rw [hradial]
    simp only [div_eq_mul_inv]
    ring
  have hq : ∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ),
      0 < ((n : ℝ) - 2) / r ^ 2 + 2 * (1 / (ε + r ^ 2)) := by
    intro r _
    have hnR : (2 : ℝ) ≤ (n : ℝ) := (Nat.cast_le (α := ℝ)).2 hn
    have hden : 0 < ε + r ^ 2 := add_pos_of_pos_of_nonneg hε (sq_nonneg r)
    exact add_pos_of_nonneg_of_pos
      (div_nonneg (sub_nonneg.mpr hnR) (sq_nonneg r))
      (mul_pos (by norm_num) (div_pos zero_lt_one hden))
  refine ⟨continuous_id.continuousOn, contDiff_id.contDiffOn, hode, rfl, rfl, ?_⟩
  intro k hkcont hksmooth hkeq hk0 hkR
  exact Internal.eqOn_Icc_of_deriv2_add_mul_deriv_sub_mul_eq_zero
    0 (1 / 2 : ℝ) k (fun r => r)
    (fun r => ((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2))
    (fun r => ((n : ℝ) - 2) / r ^ 2 + 2 * (1 / (ε + r ^ 2)))
    hkcont continuous_id.continuousOn
    (hksmooth.mono (fun _ hr => ⟨hr.1, hr.2.le⟩)) contDiff_id.contDiffOn
    hq hkeq hode hk0 hkR

end PaperFormalization.Providers
