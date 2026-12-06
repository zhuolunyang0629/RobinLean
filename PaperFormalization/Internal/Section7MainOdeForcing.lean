module

public import PaperFormalization.Internal.Section7MainOdeCalc
public import PaperFormalization.Internal.Section7MainOdeBounds
public import PaperFormalization.Internal.Section7MainOdePart

/-! # Theorem 1.2, supercritical radial ODE: removing the `A′` term (Section7MainOdeForcing)

Step of the supercritical radial ODE: from the integrated first-mode equation `V b − V a = ∫ₐᵇ (A + (κ₀ + ∫_{1/2}^τ J)/ρ)`
(`t7_radial_int` at `R = 1`, `s₁ = 0`), the function `U = V − 𝒜`, `𝒜 = ∫₀ A`, solves
`U b − U a = ∫ₐᵇ (κ₀ + ∫_{1/2}^τ J)/ρ` with `J = ρ c U + ρ f`, `f = c 𝒜 − (ρ′/ρ) A + H`,
`|𝒜(r)| ≤ C r²/2` and `|f(τ)| ≤ 2nC + C τ^{1+β}/(ε + τ²)`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

theorem section7_ode_pow_frac_le {ε β τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    τ ^ (1 + β) / (ε + τ ^ 2) ≤ τ ^ (β - 1) := by
  have h : τ ^ (1 + β) = τ ^ (β - 1) * τ ^ 2 := by
    rw [show 1 + β = (β - 1) + 2 by ring, Real.rpow_add hτ, Real.rpow_two]
  rw [h, div_le_iff₀ (by positivity)]
  have := Real.rpow_pos_of_pos hτ (β - 1)
  nlinarith

theorem section7_ode_pow_frac_le' {ε β τ : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) : τ ^ (1 + β) / (ε + τ ^ 2) ≤ 1 / ε :=
  div_le_div₀ zero_le_one (Real.rpow_le_one hτ.le hτ1 (by linarith)) hε (by nlinarith)

/-- Pointwise bound of the forcing `f = c 𝒜 − (ρ′/ρ) A + H`. -/
theorem section7_ode_f_bound (n : ℕ) (hn : 2 ≤ n) {ε γ C β τ a b d : ℝ} (hε : 0 < ε)
    (hγ : 1 ≤ γ) (hτ : 0 < τ) (hC : 0 ≤ C) (ha : |a| ≤ C * τ ^ 2 / 2) (hb : |b| ≤ C * τ)
    (hd : |d| ≤ C + C * τ ^ (1 + β) / (ε + τ ^ 2)) :
    |(((n : ℝ) - 2) / τ ^ 2 + (2 / γ) * (1 / (ε + τ ^ 2))) * a -
      (((n : ℝ) - 2) / τ + 2 * τ / (ε + τ ^ 2)) * b + d| ≤
      2 * n * C + C * τ ^ (1 + β) / (ε + τ ^ 2) := by
  have hN2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0 : ℝ) ≤ (n : ℝ) - 2 := by linarith
  have hε2 : 0 < ε + τ ^ 2 := by positivity
  have hq : τ ^ 2 / (ε + τ ^ 2) ≤ 1 := by rw [div_le_one hε2]; linarith
  have hq0 : 0 ≤ τ ^ 2 / (ε + τ ^ 2) := by positivity
  have hγ0 : 0 < γ := by linarith
  have hc0 : 0 ≤ ((n : ℝ) - 2) / τ ^ 2 + (2 / γ) * (1 / (ε + τ ^ 2)) := by positivity
  have hl0 : 0 ≤ ((n : ℝ) - 2) / τ + 2 * τ / (ε + τ ^ 2) := by positivity
  have h1 : |(((n : ℝ) - 2) / τ ^ 2 + (2 / γ) * (1 / (ε + τ ^ 2))) * a| ≤
      ((n : ℝ) - 2) * C / 2 + C := by
    rw [abs_mul, abs_of_nonneg hc0]
    have hCγ : C / γ ≤ C := by rw [div_le_iff₀ hγ0]; nlinarith
    calc _ ≤ (((n : ℝ) - 2) / τ ^ 2 + (2 / γ) * (1 / (ε + τ ^ 2))) * (C * τ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left ha hc0
      _ = ((n : ℝ) - 2) * C / 2 + C / γ * (τ ^ 2 / (ε + τ ^ 2)) := by field_simp
      _ ≤ ((n : ℝ) - 2) * C / 2 + C := by
          have : C / γ * (τ ^ 2 / (ε + τ ^ 2)) ≤ C / γ * 1 :=
            mul_le_mul_of_nonneg_left hq (by positivity)
          linarith
  have h2 : |(((n : ℝ) - 2) / τ + 2 * τ / (ε + τ ^ 2)) * b| ≤ ((n : ℝ) - 2) * C + 2 * C := by
    rw [abs_mul, abs_of_nonneg hl0]
    calc _ ≤ (((n : ℝ) - 2) / τ + 2 * τ / (ε + τ ^ 2)) * (C * τ) :=
          mul_le_mul_of_nonneg_left hb hl0
      _ = ((n : ℝ) - 2) * C + 2 * C * (τ ^ 2 / (ε + τ ^ 2)) := by field_simp
      _ ≤ ((n : ℝ) - 2) * C + 2 * C := by
          have : 2 * C * (τ ^ 2 / (ε + τ ^ 2)) ≤ 2 * C * 1 :=
            mul_le_mul_of_nonneg_left hq (by positivity)
          linarith
  have t1 := abs_add_le ((((n : ℝ) - 2) / τ ^ 2 + (2 / γ) * (1 / (ε + τ ^ 2))) * a -
      (((n : ℝ) - 2) / τ + 2 * τ / (ε + τ ^ 2)) * b) d
  have t2 := abs_add_le ((((n : ℝ) - 2) / τ ^ 2 + (2 / γ) * (1 / (ε + τ ^ 2))) * a)
      (-((((n : ℝ) - 2) / τ + 2 * τ / (ε + τ ^ 2)) * b))
  rw [abs_neg, ← sub_eq_add_neg] at t2
  nlinarith [mul_nonneg hN hC]

/-- Supercritical radial ODE, step 1: `U = V − ∫₀ A` and the bounded forcing `f`. -/
theorem section7_ode_super_forcing {n : ℕ} (hn : 2 ≤ n) {γ C β ε κ₀ : ℝ} (hγ : 1 ≤ γ)
    (hC : 0 ≤ C) (hε : 0 < ε) {ρ c J V A H : ℝ → ℝ}
    (hρ : ρ = fun r => r ^ (n - 2) * (ε + r ^ 2))
    (hc : c = fun r => ((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2)))
    (hJd : J = fun r => ρ r * c r * V r - deriv ρ r * A r + ρ r * H r -
      0 / γ * ρ r * (r / (ε + r ^ 2)))
    (hVc : ContinuousOn V (Set.Ico 0 1))
    (hbd : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      |A r| ≤ C * r ∧ |H r| ≤ C + C * r ^ (1 + β) / (ε + r ^ 2))
    (hJ : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable J volume a b)
    (hI : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun τ => A τ + (κ₀ + ∫ σ in (1 / 2 : ℝ)..τ, J σ) / ρ τ) volume a b)
    (hVeq : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      V b - V a = ∫ τ in a..b, (A τ + (κ₀ + ∫ σ in (1 / 2 : ℝ)..τ, J σ) / ρ τ)) :
    ∃ 𝒜 f : ℝ → ℝ, ContinuousOn 𝒜 (Set.Ico 0 1) ∧ 𝒜 0 = 0 ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, |𝒜 r| ≤ C * r ^ 2 / 2) ∧
      (∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        (V b - 𝒜 b) - (V a - 𝒜 a) = ∫ τ in a..b, (κ₀ + ∫ σ in (1 / 2 : ℝ)..τ, J σ) / ρ τ) ∧
      (∀ τ ∈ Set.Ioo (0 : ℝ) 1, ρ τ * f τ = J τ - ρ τ * c τ * (V τ - 𝒜 τ)) ∧
      (∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable f volume a b) ∧
      (∀ τ ∈ Set.Ioo (0 : ℝ) 1, |f τ| ≤ 2 * n * C + C * τ ^ (1 + β) / (ε + τ ^ 2)) := by
  have hOc : (Set.Ioo (0 : ℝ) 1).OrdConnected := Set.ordConnected_Ioo
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hρr : ∀ r, ρ r = r ^ (n - 2) * (ε + r ^ 2) := fun r => by rw [hρ]
  have hcr : ∀ r, c r = ((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2)) := fun r => by rw [hc]
  have hJr : ∀ r, J r = ρ r * c r * V r - deriv ρ r * A r + ρ r * H r -
      0 / γ * ρ r * (r / (ε + r ^ 2)) := fun r => by rw [hJd]
  have hρpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < ρ x := fun x hx => by
    rw [hρr]; have := hx.1; positivity
  have hρc : Continuous ρ := by rw [hρ]; exact (section7_ode_rho_contDiff (n - 2) ε).continuous
  have hcc : ContinuousOn c (Set.Ioo 0 1) := by
    rw [hc]; exact (section7_ode_c_contDiffOn n hε γ).continuousOn.mono Set.Ioo_subset_Ioi_self
  have hlog : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      deriv ρ r / ρ r = ((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2) := fun r hr => by
    rw [hρ]; exact section7_ode_rho_logderiv n hn hε hr.1
  have hΦc : ContinuousOn (fun τ => κ₀ + ∫ σ in (1 / 2 : ℝ)..τ, J σ) (Set.Ioo 0 1) :=
    continuousOn_const.add (section7_ode_primitive_continuousOn hhalf hJ)
  have hΦρ : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun τ => (κ₀ + ∫ σ in (1 / 2 : ℝ)..τ, J σ) / ρ τ) volume a b := by
    intro a ha b hb
    have hsub := hOc.uIcc_subset ha hb
    exact ((hΦc.mono hsub).div hρc.continuousOn
      (fun x hx => (hρpos x (hsub hx)).ne')).intervalIntegrable
  have hAab : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable A volume a b := by
    intro a ha b hb
    have := (hI a ha b hb).sub (hΦρ a ha b hb)
    simpa only [add_sub_cancel_right] using this
  have hA0 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable A volume 0 s := by
    intro s hs
    refine section7_ode_intervalIntegrable_of_bdd (M := C) hs.1
      (fun a ha => hAab a ⟨ha.1, ha.2.trans hs.2⟩ s hs) (fun x hx => ?_)
    have hx1 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_lt hx.2 hs.2⟩
    have := (hbd x hx1).1
    nlinarith [hx1.2]
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : ℝ → ℝ, 𝒜 = fun r => ∫ τ in (0 : ℝ)..r, A τ := ⟨_, rfl⟩
  have h𝒜r : ∀ r, 𝒜 r = ∫ τ in (0 : ℝ)..r, A τ := fun r => by rw [h𝒜]
  have h𝒜c : ContinuousOn 𝒜 (Set.Ico 0 1) := by
    rw [h𝒜]; exact section7_ode_primitive0_continuousOn hA0
  have h𝒜0 : 𝒜 0 = 0 := by rw [h𝒜r, intervalIntegral.integral_same]
  have h𝒜b : ∀ r ∈ Set.Ioo (0 : ℝ) 1, |𝒜 r| ≤ C * r ^ 2 / 2 := by
    intro r hr
    rw [h𝒜r]
    calc |∫ τ in (0 : ℝ)..r, A τ| ≤ ∫ τ in (0 : ℝ)..r, |A τ| :=
          intervalIntegral.abs_integral_le_integral_abs hr.1.le
      _ ≤ ∫ τ in (0 : ℝ)..r, C * τ :=
          intervalIntegral.integral_mono_on_of_le_Ioo hr.1.le (hA0 r hr).abs
            (intervalIntegral.intervalIntegrable_id.const_mul C)
            (fun τ hτ => (hbd τ ⟨hτ.1, hτ.2.trans hr.2⟩).1)
      _ = C * r ^ 2 / 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have h𝒜sub : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      𝒜 b - 𝒜 a = ∫ τ in a..b, A τ := by
    intro a ha b hb
    rw [h𝒜r, h𝒜r, intervalIntegral.integral_interval_sub_left (hA0 b hb) (hA0 a ha)]
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun τ => c τ * 𝒜 τ - deriv ρ τ / ρ τ * A τ + H τ :=
    ⟨_, rfl⟩
  have hfr : ∀ τ, f τ = c τ * 𝒜 τ - deriv ρ τ / ρ τ * A τ + H τ := fun τ => by rw [hf]
  have hρf : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ρ τ * f τ = J τ - ρ τ * c τ * (V τ - 𝒜 τ) := by
    intro τ hτ
    have hρτ := (hρpos τ hτ).ne'
    have h1 : ρ τ * (deriv ρ τ / ρ τ * A τ) = deriv ρ τ * A τ := by field_simp
    rw [hfr, hJr]
    simp only [zero_div, zero_mul, sub_zero]
    linear_combination (-1 : ℝ) * h1
  refine ⟨𝒜, f, h𝒜c, h𝒜0, h𝒜b, ?_, hρf, ?_, ?_⟩
  · intro a ha b hb
    have e1 := hVeq a ha b hb
    have e2 := h𝒜sub a ha b hb
    have e3 := intervalIntegral.integral_add (hAab a ha b hb) (hΦρ a ha b hb)
    linarith
  · intro a ha b hb
    have hsub := hOc.uIcc_subset ha hb
    have hcU : ContinuousOn (fun τ => ρ τ * c τ * (V τ - 𝒜 τ)) (Set.uIcc a b) :=
      (hρc.continuousOn.mul (hcc.mono hsub)).mul
        ((hVc.sub h𝒜c).mono (hsub.trans Set.Ioo_subset_Ico_self))
    have hinv : ContinuousOn (fun x => 1 / ρ x) (Set.uIcc a b) :=
      continuousOn_const.div hρc.continuousOn (fun x hx => (hρpos x (hsub hx)).ne')
    have h1 := ((hJ a ha b hb).sub hcU.intervalIntegrable).mul_continuousOn hinv
    refine (intervalIntegrable_congr (fun x hx => ?_)).mp h1
    have hx' := hsub (Set.uIoc_subset_uIcc hx)
    have hρx := (hρpos x hx').ne'
    show (J x - ρ x * c x * (V x - 𝒜 x)) * (1 / ρ x) = f x
    rw [← hρf x hx']
    field_simp
  · intro τ hτ
    rw [hfr, hcr, hlog τ hτ]
    exact section7_ode_f_bound n hn hε hγ hτ.1 hC (h𝒜b τ hτ) (hbd τ hτ).1 (hbd τ hτ).2

end PaperFormalization.Internal

end
