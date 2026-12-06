module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperFormalization.Internal.Section6ZeroModeBarrier
public import PaperFormalization.Internal.Section5RadialComparisonSign
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Lemma 6.1: radial comparison with the power barrier `r ^ a`

For the `d = 1` radial zero-mode ODE (`n = 2`) with `V'(0) = 0`, and `0 < a ≤ 1`, `a² + a ≤ 2 / γ`:
`|V ρ - V 0| ≤ (ρ / R) ^ a |V R - V 0|` for `0 < ρ < R < R₀`.
Cases: `V 0 > 0` (monotonicity from the Section 5 sign result plus the one-sided comparison
with `f = V - V 0 - k r ^ a`), `V 0 = 0` (two-sided comparison `± V - k r ^ a`, no monotonicity needed),
`V 0 < 0` (apply the first case to `-V`).
-/

set_option autoImplicit false

public section

open Set
open scoped ContDiff

namespace PaperFormalization.Internal

private theorem section6_rpow_ratio (ρ R a c : ℝ) (hρ : 0 < ρ) (hR : 0 < R) :
    c / R ^ a * ρ ^ a = (ρ / R) ^ a * c := by
  have hRa : 0 < R ^ a := Real.rpow_pos_of_pos hR a
  rw [Real.div_rpow hρ.le hR.le]
  field_simp

/-- Positive center value: power-barrier comparison. -/
theorem section6_radial_power_comparison_of_positive_initial (d : ℕ) (hd1 : d = 1)
    (R₀ ε γ a : ℝ) (hR₀ : 0 < R₀) (hε : 0 < ε) (hγ : 0 < γ) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hquad : a ^ 2 + a ≤ 2 / γ) (V : ℝ → ℝ)
    (hV : ContDiffOn ℝ 2 V (Ioo (-R₀) R₀)) (hV0' : deriv V 0 = 0) (hV0 : 0 < V 0)
    (hode : ∀ r ∈ Ioo 0 R₀,
      deriv (deriv V) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) * deriv V r -
        2 / (γ * (ε + r ^ 2)) * V r = 0) :
    ∀ (ρ R : ℝ), 0 < ρ → ρ < R → R < R₀ →
      |V ρ - V 0| ≤ (ρ / R) ^ a * |V R - V 0| := by
  intro ρ R hρ hρR hRR
  have hdR : (d : ℝ) = 1 := by rw [hd1, Nat.cast_one]
  have hd : 1 ≤ d := hd1.ge
  have hR : 0 < R := hρ.trans hρR
  have hRa : 0 < R ^ a := Real.rpow_pos_of_pos hR a
  have hinc := section5_radial_positive_initial_strict_increase d hd R₀ ε γ hR₀ hε hγ V
    hV hV0' hV0 hode
  have hVρ : V 0 < V ρ := hinc ρ ⟨hρ, hρR.trans hRR⟩
  have hVR : V 0 < V R := hinc R ⟨hR, hRR⟩
  have hk : 0 ≤ (V R - V 0) / R ^ a := div_nonneg (by linarith) hRa.le
  have hkR : (V R - V 0) / R ^ a * R ^ a = V R - V 0 := by field_simp
  have hcore := section6_power_comparison_core d hdR R₀ ε γ a hε hγ ha0 ha1 hquad V hV hode
    1 (V 0) ((V R - V 0) / R ^ a) R hV0.le hk hR hRR (by linarith) (by linarith)
    ρ ⟨hρ.le, hρR.le⟩
  rw [abs_of_pos (sub_pos.mpr hVρ), abs_of_pos (sub_pos.mpr hVR),
    ← section6_rpow_ratio ρ R a (V R - V 0) hρ hR]
  linarith

/-- Zero center value: two-sided power-barrier comparison. -/
theorem section6_radial_power_comparison_at_zero (d : ℕ) (hd1 : d = 1)
    (R₀ ε γ a : ℝ) (hε : 0 < ε) (hγ : 0 < γ) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hquad : a ^ 2 + a ≤ 2 / γ) (V : ℝ → ℝ)
    (hV : ContDiffOn ℝ 2 V (Ioo (-R₀) R₀)) (hV0 : V 0 = 0)
    (hode : ∀ r ∈ Ioo 0 R₀,
      deriv (deriv V) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) * deriv V r -
        2 / (γ * (ε + r ^ 2)) * V r = 0) :
    ∀ (ρ R : ℝ), 0 < ρ → ρ < R → R < R₀ →
      |V ρ - V 0| ≤ (ρ / R) ^ a * |V R - V 0| := by
  intro ρ R hρ hρR hRR
  have hdR : (d : ℝ) = 1 := by rw [hd1, Nat.cast_one]
  have hR : 0 < R := hρ.trans hρR
  have hRa : 0 < R ^ a := Real.rpow_pos_of_pos hR a
  have hk : 0 ≤ |V R| / R ^ a := div_nonneg (abs_nonneg _) hRa.le
  have hkR : |V R| / R ^ a * R ^ a = |V R| := by field_simp
  have hup := section6_power_comparison_core d hdR R₀ ε γ a hε hγ ha0 ha1 hquad V hV hode
    1 0 (|V R| / R ^ a) R le_rfl hk hR hRR (by rw [hV0]; norm_num)
    (by rw [hkR]; linarith [le_abs_self (V R)]) ρ ⟨hρ.le, hρR.le⟩
  have hlo := section6_power_comparison_core d hdR R₀ ε γ a hε hγ ha0 ha1 hquad V hV hode
    (-1) 0 (|V R| / R ^ a) R le_rfl hk hR hRR (by rw [hV0]; norm_num)
    (by rw [hkR]; linarith [neg_abs_le (V R)]) ρ ⟨hρ.le, hρR.le⟩
  rw [hV0, sub_zero, sub_zero, ← section6_rpow_ratio ρ R a |V R| hρ hR]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Power-barrier radial comparison for the `d = 1` zero-mode ODE (all center values). -/
theorem section6_radial_power_comparison (d : ℕ) (hd1 : d = 1)
    (R₀ ε γ a : ℝ) (hR₀ : 0 < R₀) (hε : 0 < ε) (hγ : 0 < γ) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hquad : a ^ 2 + a ≤ 2 / γ) (V : ℝ → ℝ)
    (hV : ContDiffOn ℝ 2 V (Ioo (-R₀) R₀)) (hV0' : deriv V 0 = 0)
    (hode : ∀ r ∈ Ioo 0 R₀,
      deriv (deriv V) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) * deriv V r -
        2 / (γ * (ε + r ^ 2)) * V r = 0) :
    ∀ (ρ R : ℝ), 0 < ρ → ρ < R → R < R₀ →
      |V ρ - V 0| ≤ (ρ / R) ^ a * |V R - V 0| := by
  intro ρ R hρ hρR hRR
  rcases lt_trichotomy (V 0) 0 with hV0neg | hV0zero | hV0pos
  · let W : ℝ → ℝ := fun r => -V r
    have hWreg : ContDiffOn ℝ 2 W (Ioo (-R₀) R₀) := by
      simpa [W] using hV.neg
    have hW0' : deriv W 0 = 0 := by
      change deriv (-V) 0 = 0
      rw [deriv.neg, hV0']
      simp
    have hW0 : 0 < W 0 := by
      simpa [W] using neg_pos.mpr hV0neg
    have hWfirst : deriv (-V) = -deriv V := by
      funext r
      exact deriv.neg
    have hWsecond : deriv (deriv (-V)) = -deriv (deriv V) := by
      rw [hWfirst, deriv.neg']
      rfl
    have hWode : ∀ r ∈ Ioo 0 R₀,
        deriv (deriv W) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) * deriv W r -
          2 / (γ * (ε + r ^ 2)) * W r = 0 := by
      intro r hr
      change deriv (deriv (-V)) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) *
        deriv (-V) r - 2 / (γ * (ε + r ^ 2)) * (-V r) = 0
      rw [hWsecond, hWfirst]
      change -deriv (deriv V) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) *
        (-deriv V r) - 2 / (γ * (ε + r ^ 2)) * (-V r) = 0
      calc
        _ = -(deriv (deriv V) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) *
            deriv V r - 2 / (γ * (ε + r ^ 2)) * V r) := by ring
        _ = 0 := by rw [hode r hr]; simp
    have hcomp := section6_radial_power_comparison_of_positive_initial d hd1 R₀ ε γ a hR₀ hε hγ
      ha0 ha1 hquad W hWreg hW0' hW0 hWode ρ R hρ hρR hRR
    have hleft : |W ρ - W 0| = |V ρ - V 0| := by
      rw [show W ρ - W 0 = -(V ρ - V 0) by simp only [W]; ring, abs_neg]
    have hright : |W R - W 0| = |V R - V 0| := by
      rw [show W R - W 0 = -(V R - V 0) by simp only [W]; ring, abs_neg]
    rw [← hleft, ← hright]
    exact hcomp
  · exact section6_radial_power_comparison_at_zero d hd1 R₀ ε γ a hε hγ ha0 ha1 hquad V hV
      hV0zero hode ρ R hρ hρR hRR
  · exact section6_radial_power_comparison_of_positive_initial d hd1 R₀ ε γ a hR₀ hε hγ
      ha0 ha1 hquad V hV hV0' hV0pos hode ρ R hρ hρR hRR

end PaperFormalization.Internal

end
