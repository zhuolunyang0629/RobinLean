module

public import PaperFormalization.Internal.Section7MainOdeCalc
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.DefEqTransformations

/-! # Theorem 1.2, critical radial ODE: the explicit logarithmic solution (Section7MainOdeCritLog)

In the critical case (`γ = 1`, `h = r`), `P(r) = −k r (log(ε + r²) − log ε)` solves
`(ρ P′)′ = ρ c P − 2(n+1) k ρ r/(ε + r²)` on `(0,1)` (`ρ = r^{n−2}(ε + r²)`, `c = (n−2)/r² + 2/(ε + r²)`),
stated in the integrated form of `t7_radial_int`. With `k = s₁/(2(n+1))` this is the particular solution of the
`s₁`-term of the first-mode equation. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

theorem section7_ode_rho_hasDerivAt_log (n : ℕ) (hn : 2 ≤ n) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => r ^ (n - 2) * (ε + r ^ 2))
      (r ^ (n - 2) * (ε + r ^ 2) * (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2))) r := by
  have hd : HasDerivAt (fun r : ℝ => r ^ (n - 2) * (ε + r ^ 2))
      (deriv (fun r : ℝ => r ^ (n - 2) * (ε + r ^ 2)) r) r :=
    ((section7_ode_rho_contDiff (n - 2) ε).differentiable (by simp) r).hasDerivAt
  have e := section7_ode_rho_logderiv n hn hε hr
  have hρ0 : r ^ (n - 2) * (ε + r ^ 2) ≠ 0 := by positivity
  refine hd.congr_deriv ?_
  rw [← e]
  field_simp

theorem section7_ode_crit_log (n : ℕ) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    ∃ κ : ℝ, ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      -k * b * (Real.log (ε + b ^ 2) - Real.log ε) - -k * a * (Real.log (ε + a ^ 2) - Real.log ε) =
      ∫ τ in a..b, (κ + ∫ σ in (1 / 2 : ℝ)..τ,
        (σ ^ (n - 2) * (ε + σ ^ 2) * (((n : ℝ) - 2) / σ ^ 2 + (2 / 1) * (1 / (ε + σ ^ 2))) *
          (-k * σ * (Real.log (ε + σ ^ 2) - Real.log ε)) -
          2 * ((n : ℝ) + 1) * k * (σ ^ (n - 2) * (ε + σ ^ 2)) * (σ / (ε + σ ^ 2)))) /
        (τ ^ (n - 2) * (ε + τ ^ 2)) := by
  have hOc : (Set.Ioo (0 : ℝ) 1).OrdConnected := Set.ordConnected_Ioo
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hE : ∀ r : ℝ, 0 < ε + r ^ 2 := fun r => by positivity
  have h1 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => ε + r ^ 2) (2 * r) r := fun r => by
    simpa using (hasDerivAt_pow 2 r).const_add ε
  have hL : ∀ r : ℝ, HasDerivAt (fun r : ℝ => Real.log (ε + r ^ 2) - Real.log ε)
      (2 * r / (ε + r ^ 2)) r := fun r => ((h1 r).log (hE r).ne').sub_const _
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, D = fun r =>
      -k * (Real.log (ε + r ^ 2) - Real.log ε) + -k * r * (2 * r / (ε + r ^ 2)) := ⟨_, rfl⟩
  have hPd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => -k * r * (Real.log (ε + r ^ 2) - Real.log ε))
      (D r) r := fun r => by
    rw [hD]
    exact (((hasDerivAt_id' r).const_mul (-k)).mul (hL r)).congr_deriv (by ring)
  have hDc : Continuous D := by
    rw [hD]
    refine Continuous.add (continuous_const.mul ((Continuous.log (by fun_prop)
      (fun r => (hE r).ne')).sub continuous_const))
      ((continuous_const.mul continuous_id).mul (Continuous.div (by fun_prop) (by fun_prop)
        (fun r => (hE r).ne')))
  have hRc : ContinuousOn (fun σ : ℝ => σ ^ (n - 2) * (ε + σ ^ 2) *
      (((n : ℝ) - 2) / σ ^ 2 + (2 / 1) * (1 / (ε + σ ^ 2))) *
        (-k * σ * (Real.log (ε + σ ^ 2) - Real.log ε)) -
        2 * ((n : ℝ) + 1) * k * (σ ^ (n - 2) * (ε + σ ^ 2)) * (σ / (ε + σ ^ 2))) (Set.Ioo 0 1) := by
    have hc : ContinuousOn (fun r : ℝ => ((n : ℝ) - 2) / r ^ 2 + (2 / 1) * (1 / (ε + r ^ 2)))
        (Set.Ioo 0 1) :=
      (section7_ode_c_contDiffOn n hε 1).continuousOn.mono Set.Ioo_subset_Ioi_self
    have hlog : Continuous (fun σ : ℝ => Real.log (ε + σ ^ 2) - Real.log ε) :=
      (Continuous.log (by fun_prop) (fun r => (hE r).ne')).sub continuous_const
    refine ContinuousOn.sub ((((section7_ode_rho_contDiff (n - 2) ε).continuous.continuousOn).mul hc).mul
      ((continuous_const.mul continuous_id).mul hlog).continuousOn) ?_
    exact ((continuous_const.mul (section7_ode_rho_contDiff (n - 2) ε).continuous).mul
      (Continuous.div continuous_id (by fun_prop) (fun r => (hE r).ne'))).continuousOn
  have hQd : ∀ σ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun r => r ^ (n - 2) * (ε + r ^ 2) * D r)
      (σ ^ (n - 2) * (ε + σ ^ 2) * (((n : ℝ) - 2) / σ ^ 2 + (2 / 1) * (1 / (ε + σ ^ 2))) *
        (-k * σ * (Real.log (ε + σ ^ 2) - Real.log ε)) -
        2 * ((n : ℝ) + 1) * k * (σ ^ (n - 2) * (ε + σ ^ 2)) * (σ / (ε + σ ^ 2))) σ := by
    intro σ hσ
    have hσ0 : σ ≠ 0 := hσ.1.ne'
    have hE0 : ε + σ ^ 2 ≠ 0 := (hE σ).ne'
    have h2 : HasDerivAt (fun r : ℝ => 2 * r) 2 σ := by
      simpa using (hasDerivAt_id' σ).const_mul (2 : ℝ)
    have hDd := ((hL σ).const_mul (-k)).add
      (((hasDerivAt_id' σ).const_mul (-k)).mul (h2.div (h1 σ) hE0))
    have hρd := section7_ode_rho_hasDerivAt_log n hn hε hσ.1
    rw [hD]
    refine (hρd.mul hDd).congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply]
    field_simp
    ring
  have hQ : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, τ ^ (n - 2) * (ε + τ ^ 2) * D τ =
      (1 / 2 : ℝ) ^ (n - 2) * (ε + (1 / 2 : ℝ) ^ 2) * D (1 / 2) + ∫ σ in (1 / 2 : ℝ)..τ,
        (σ ^ (n - 2) * (ε + σ ^ 2) * (((n : ℝ) - 2) / σ ^ 2 + (2 / 1) * (1 / (ε + σ ^ 2))) *
          (-k * σ * (Real.log (ε + σ ^ 2) - Real.log ε)) -
          2 * ((n : ℝ) + 1) * k * (σ ^ (n - 2) * (ε + σ ^ 2)) * (σ / (ε + σ ^ 2))) := by
    intro τ hτ
    have hsub := hOc.uIcc_subset hhalf hτ
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hQd x (hsub hx))
      (hRc.mono hsub).intervalIntegrable
    linarith
  refine ⟨(1 / 2 : ℝ) ^ (n - 2) * (ε + (1 / 2 : ℝ) ^ 2) * D (1 / 2), fun a ha b hb => ?_⟩
  have hsub := hOc.uIcc_subset ha hb
  calc -k * b * (Real.log (ε + b ^ 2) - Real.log ε) - -k * a * (Real.log (ε + a ^ 2) - Real.log ε)
      = ∫ τ in a..b, D τ :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hPd x)
          (hDc.intervalIntegrable a b)).symm
    _ = _ := by
        apply intervalIntegral.integral_congr
        intro τ hτ
        have hτO := hsub hτ
        have hρ0 : τ ^ (n - 2) * (ε + τ ^ 2) ≠ 0 := by have := hτO.1; positivity
        beta_reduce
        rw [eq_div_iff hρ0, mul_comm]
        exact hQ τ hτO

end PaperFormalization.Internal

end
