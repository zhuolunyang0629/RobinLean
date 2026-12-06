module

public import PaperFormalization.Internal.Section7MainOdeCritLog
public import PaperFormalization.Internal.Section7MainOdePart
public import Mathlib.Tactic.DefEqTransformations

/-! # Theorem 1.2, critical radial ODE: removing the `s₁`-term (Section7MainOdeCritShift)

Critical case `γ = 1`: if `V` solves the integrated first-mode equation with the `s₁`-term
(`t7_radial_int n 1 ε 1 C β s₁`), then `W = V − P`, `P(r) = −k r (log(ε + r²) − log ε)`, `k = s₁/(2(n+1))`,
solves it with `s₁ = 0` (same `A`, `H`, shifted `κ₀`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

theorem section7_ode_crit_shift {n : ℕ} (hn : 2 ≤ n) {ε s₁ κ₀ : ℝ} (hε : 0 < ε)
    {ρ c J V A H : ℝ → ℝ}
    (hρ : ρ = fun r => r ^ (n - 2) * (ε + r ^ 2))
    (hc : c = fun r => ((n : ℝ) - 2) / r ^ 2 + (2 / 1) * (1 / (ε + r ^ 2)))
    (hJd : J = fun r => ρ r * c r * V r - deriv ρ r * A r + ρ r * H r -
      s₁ / 1 * ρ r * (r / (ε + r ^ 2)))
    (hVc : ContinuousOn V (Set.Ico 0 1))
    (hJ : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable J volume a b)
    (hI : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun τ => A τ + (κ₀ + ∫ σ in (1 / 2 : ℝ)..τ, J σ) / ρ τ) volume a b)
    (hVeq : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      V b - V a = ∫ τ in a..b, (A τ + (κ₀ + ∫ σ in (1 / 2 : ℝ)..τ, J σ) / ρ τ)) :
    ∃ κ₁ : ℝ,
      let W : ℝ → ℝ := fun r => V r -
        -(s₁ / (2 * ((n : ℝ) + 1))) * r * (Real.log (ε + r ^ 2) - Real.log ε)
      let JW : ℝ → ℝ := fun r => ρ r * c r * W r - deriv ρ r * A r + ρ r * H r -
        0 / 1 * ρ r * (r / (ε + r ^ 2))
      ContinuousOn W (Set.Ico 0 1) ∧ W 0 = V 0 ∧
      (∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable JW volume a b) ∧
      (∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        IntervalIntegrable (fun τ => A τ + (κ₁ + ∫ σ in (1 / 2 : ℝ)..τ, JW σ) / ρ τ) volume a b) ∧
      (∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        W b - W a = ∫ τ in a..b, (A τ + (κ₁ + ∫ σ in (1 / 2 : ℝ)..τ, JW σ) / ρ τ)) := by
  have hOc : (Set.Ioo (0 : ℝ) 1).OrdConnected := Set.ordConnected_Ioo
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set k : ℝ := s₁ / (2 * ((n : ℝ) + 1)) with hk
  have hks : s₁ / 1 = 2 * ((n : ℝ) + 1) * k := by rw [hk]; field_simp
  obtain ⟨κs, hP⟩ := section7_ode_crit_log n hn hε k
  have hρr : ∀ r, ρ r = r ^ (n - 2) * (ε + r ^ 2) := fun r => by rw [hρ]
  have hcr : ∀ r, c r = ((n : ℝ) - 2) / r ^ 2 + (2 / 1) * (1 / (ε + r ^ 2)) := fun r => by rw [hc]
  have hρpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < ρ x := fun x hx => by
    rw [hρr]; have := hx.1; positivity
  have hρc : Continuous ρ := by rw [hρ]; exact (section7_ode_rho_contDiff (n - 2) ε).continuous
  have hcc : ContinuousOn c (Set.Ioo 0 1) := by
    rw [hc]; exact (section7_ode_c_contDiffOn n hε 1).continuousOn.mono Set.Ioo_subset_Ioi_self
  have hE : ∀ r : ℝ, 0 < ε + r ^ 2 := fun r => by positivity
  have hPc : Continuous (fun r : ℝ => -k * r * (Real.log (ε + r ^ 2) - Real.log ε)) :=
    (continuous_const.mul continuous_id).mul
      ((Continuous.log (by fun_prop) (fun r => (hE r).ne')).sub continuous_const)
  -- the forcing of `P`
  obtain ⟨Rs, hRs⟩ : ∃ Rs : ℝ → ℝ, Rs = fun σ =>
      σ ^ (n - 2) * (ε + σ ^ 2) * (((n : ℝ) - 2) / σ ^ 2 + (2 / 1) * (1 / (ε + σ ^ 2))) *
        (-k * σ * (Real.log (ε + σ ^ 2) - Real.log ε)) -
        2 * ((n : ℝ) + 1) * k * (σ ^ (n - 2) * (ε + σ ^ 2)) * (σ / (ε + σ ^ 2)) := ⟨_, rfl⟩
  have hRsc : ContinuousOn Rs (Set.Ioo 0 1) := by
    have h1 : ContinuousOn (fun σ => ρ σ * c σ * (-k * σ * (Real.log (ε + σ ^ 2) - Real.log ε)) -
        2 * ((n : ℝ) + 1) * k * ρ σ * (σ / (ε + σ ^ 2))) (Set.Ioo 0 1) :=
      ((hρc.continuousOn.mul hcc).mul hPc.continuousOn).sub
        ((continuous_const.mul hρc).mul (Continuous.div continuous_id (by fun_prop)
          (fun r => (hE r).ne'))).continuousOn
    refine h1.congr (fun σ _ => ?_)
    simp only [hRs, hρr, hcr]
  -- `J − JW = Rs` pointwise
  have hJW : ∀ r, J r - (ρ r * c r * (V r - -k * r * (Real.log (ε + r ^ 2) - Real.log ε)) -
      deriv ρ r * A r + ρ r * H r - 0 / 1 * ρ r * (r / (ε + r ^ 2))) = Rs r := by
    intro r
    rw [hJd, hRs, hks]
    simp only [hρr, hcr, zero_div, zero_mul, sub_zero]
    ring
  have hRsI : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable Rs volume a b :=
    fun a ha b hb => (hRsc.mono (hOc.uIcc_subset ha hb)).intervalIntegrable
  have hJWI : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable
      (fun r => ρ r * c r * (V r - -k * r * (Real.log (ε + r ^ 2) - Real.log ε)) -
        deriv ρ r * A r + ρ r * H r - 0 / 1 * ρ r * (r / (ε + r ^ 2))) volume a b := by
    intro a ha b hb
    refine (intervalIntegrable_congr (fun x _ => ?_)).mp ((hJ a ha b hb).sub (hRsI a ha b hb))
    have := hJW x
    linarith
  -- the primitives
  have hprim : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, (∫ σ in (1 / 2 : ℝ)..τ, J σ) - ∫ σ in (1 / 2 : ℝ)..τ, Rs σ =
      ∫ σ in (1 / 2 : ℝ)..τ, (ρ σ * c σ * (V σ - -k * σ * (Real.log (ε + σ ^ 2) - Real.log ε)) -
        deriv ρ σ * A σ + ρ σ * H σ - 0 / 1 * ρ σ * (σ / (ε + σ ^ 2))) := by
    intro τ hτ
    rw [← intervalIntegral.integral_sub (hJ _ hhalf _ hτ) (hRsI _ hhalf _ hτ)]
    apply intervalIntegral.integral_congr
    intro σ _
    have := hJW σ
    beta_reduce
    linarith
  have hPrim : ContinuousOn (fun τ => κs + ∫ σ in (1 / 2 : ℝ)..τ, Rs σ) (Set.Ioo 0 1) :=
    continuousOn_const.add (section7_ode_primitive_continuousOn hhalf hRsI)
  have hPρ : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun τ => (κs + ∫ σ in (1 / 2 : ℝ)..τ, Rs σ) / ρ τ) volume a b := by
    intro a ha b hb
    have hsub := hOc.uIcc_subset ha hb
    exact ((hPrim.mono hsub).div hρc.continuousOn
      (fun x hx => (hρpos x (hsub hx)).ne')).intervalIntegrable
  have hpt : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, A τ + (κ₀ + ∫ σ in (1 / 2 : ℝ)..τ, J σ) / ρ τ -
      (κs + ∫ σ in (1 / 2 : ℝ)..τ, Rs σ) / ρ τ =
      A τ + (κ₀ - κs + ∫ σ in (1 / 2 : ℝ)..τ,
        (ρ σ * c σ * (V σ - -k * σ * (Real.log (ε + σ ^ 2) - Real.log ε)) -
          deriv ρ σ * A σ + ρ σ * H σ - 0 / 1 * ρ σ * (σ / (ε + σ ^ 2)))) / ρ τ := by
    intro τ hτ
    rw [← hprim τ hτ]
    ring
  refine ⟨κ₀ - κs, (hVc.sub hPc.continuousOn), by simp, hJWI, ?_, ?_⟩
  · intro a ha b hb
    have hsub := hOc.uIcc_subset ha hb
    refine (intervalIntegrable_congr (fun x hx => ?_)).mp ((hI a ha b hb).sub (hPρ a ha b hb))
    beta_reduce
    exact hpt x (hsub (Set.uIoc_subset_uIcc hx))
  · intro a ha b hb
    have hsub := hOc.uIcc_subset ha hb
    have e1 := hVeq a ha b hb
    have e2 : -k * b * (Real.log (ε + b ^ 2) - Real.log ε) -
        -k * a * (Real.log (ε + a ^ 2) - Real.log ε) =
        ∫ τ in a..b, (κs + ∫ σ in (1 / 2 : ℝ)..τ, Rs σ) / (τ ^ (n - 2) * (ε + τ ^ 2)) := by
      rw [hRs]; exact hP a ha b hb
    have e3 := intervalIntegral.integral_sub (hI a ha b hb) (hPρ a ha b hb)
    have e4 : ∫ τ in a..b, (A τ + (κ₀ + ∫ σ in (1 / 2 : ℝ)..τ, J σ) / ρ τ -
        (κs + ∫ σ in (1 / 2 : ℝ)..τ, Rs σ) / ρ τ) =
        ∫ τ in a..b, (A τ + (κ₀ - κs + ∫ σ in (1 / 2 : ℝ)..τ,
          (ρ σ * c σ * (V σ - -k * σ * (Real.log (ε + σ ^ 2) - Real.log ε)) -
            deriv ρ σ * A σ + ρ σ * H σ - 0 / 1 * ρ σ * (σ / (ε + σ ^ 2)))) / ρ τ) :=
      intervalIntegral.integral_congr (fun τ hτ => hpt τ (hsub hτ))
    have e5 : ∫ τ in a..b, (κs + ∫ σ in (1 / 2 : ℝ)..τ, Rs σ) / ρ τ =
        ∫ τ in a..b, (κs + ∫ σ in (1 / 2 : ℝ)..τ, Rs σ) / (τ ^ (n - 2) * (ε + τ ^ 2)) :=
      intervalIntegral.integral_congr (fun τ _ => by simp only [hρr])
    show V b - -k * b * (Real.log (ε + b ^ 2) - Real.log ε) -
      (V a - -k * a * (Real.log (ε + a ^ 2) - Real.log ε)) =
      ∫ τ in a..b, (A τ + (κ₀ - κs + ∫ σ in (1 / 2 : ℝ)..τ,
        (ρ σ * c σ * (V σ - -k * σ * (Real.log (ε + σ ^ 2) - Real.log ε)) -
          deriv ρ σ * A σ + ρ σ * H σ - 0 / 1 * ρ σ * (σ / (ε + σ ^ 2)))) / ρ τ)
    linarith

end PaperFormalization.Internal

end
