module

public import PaperFormalization.Internal.Section7MainStatementsRadial
public import PaperFormalization.Internal.Section7MainOdeCalc

/-! # Theorem 1.2, homogeneous radial ODE: the homogeneous radial equation (Section7MainOdeHom)

The homogeneous radial ODE: a continuous `k` on `[0,1)` with `k 0 = 0`
solving the integrated homogeneous radial equation on `(0,1)` is `2 k(1/2) · h` on `[0,1/2]`, where `h` is
the normalized solution. Route: bootstrap to `C^∞` (`section7_ode_integrated_smooth`), then the frozen
uniqueness (`radial_ode_statement` for `γ > 1`, `critical_radial_ode_statement` for `γ = 1`) applied to
`k + (1 − 2k(1/2)) h`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

/-- Core of the homogeneous radial ODE, given the uniqueness of the normalized problem with target `h`. -/
theorem section7_ode_hom_core {n : ℕ} (hn : 2 ≤ n) {ε γ : ℝ} (hε : 0 < ε) {k h : ℝ → ℝ} {κ₀ : ℝ}
    (hnorm : t7_ode_normalized n ε γ h) (hkc : ContinuousOn k (Set.Ico 0 1)) (hk0 : k 0 = 0)
    (hint : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      k b - k a = ∫ τ in a..b, (κ₀ + ∫ σ in (1 / 2 : ℝ)..τ,
        σ ^ (n - 2) * (ε + σ ^ 2) * (((n : ℝ) - 2) / σ ^ 2 + (2 / γ) * (1 / (ε + σ ^ 2))) * k σ) /
          (τ ^ (n - 2) * (ε + τ ^ 2)))
    (huniq : ∀ m : ℝ → ℝ, ContinuousOn m (Set.Icc 0 (1 / 2)) →
      ContDiffOn ℝ ∞ m (Set.Ioc 0 (1 / 2)) →
      (∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), deriv (deriv m) r +
        (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv m r -
        (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * m r = 0) →
      m 0 = 0 → m (1 / 2) = 1 / 2 → ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), m r = h r) :
    ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), k r = 2 * k (1 / 2) * h r := by
  have hρs : ContDiffOn ℝ ∞ (fun r : ℝ => r ^ (n - 2) * (ε + r ^ 2)) (Set.Ioo 0 1) :=
    (section7_ode_rho_contDiff (n - 2) ε).contDiffOn
  have hρ0 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ^ (n - 2) * (ε + x ^ 2) ≠ 0 := by
    intro x hx
    have hx0 : 0 < x := hx.1
    positivity
  have hcs : ContDiffOn ℝ ∞ (fun r : ℝ => ((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2)))
      (Set.Ioo 0 1) :=
    (section7_ode_c_contDiffOn n hε γ).mono Set.Ioo_subset_Ioi_self
  have hkO : ContinuousOn k (Set.Ioo 0 1) := hkc.mono Set.Ioo_subset_Ico_self
  obtain ⟨hks, hkL⟩ := section7_ode_integrated_smooth isOpen_Ioo Set.ordConnected_Ioo
    (x₀ := 1 / 2) (by norm_num) hρs hρ0 hcs hkO hint
  have hkL' : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv k) r + (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv k r -
        (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * k r = 0 := by
    intro r hr
    rw [← section7_ode_rho_logderiv n hn hε hr.1]
    exact hkL r hr
  obtain ⟨hhc, hhs, hhL, hh0, hhhalf⟩ := hnorm
  have hsub : Set.Ioo (0 : ℝ) (1 / 2) ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_right (by norm_num)
  have hmc : ContinuousOn (fun x => k x + (1 - 2 * k (1 / 2)) * h x) (Set.Icc 0 (1 / 2)) :=
    (hkc.mono (Set.Icc_subset_Ico_right (by norm_num))).add (continuousOn_const.mul hhc)
  have hms : ContDiffOn ℝ ∞ (fun x => k x + (1 - 2 * k (1 / 2)) * h x) (Set.Ioc 0 (1 / 2)) :=
    (hks.mono (Set.Ioc_subset_Ioo_right (by norm_num))).add (contDiffOn_const.mul hhs)
  have hmL : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
      deriv (deriv (fun x => k x + (1 - 2 * k (1 / 2)) * h x)) r +
        (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) *
          deriv (fun x => k x + (1 - 2 * k (1 / 2)) * h x) r -
        (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) *
          (k r + (1 - 2 * k (1 / 2)) * h r) = 0 := by
    intro r hr
    obtain ⟨h1, h2⟩ := section7_ode_deriv_combo isOpen_Ioo (hks.mono hsub)
      (hhs.mono Set.Ioo_subset_Ioc_self) (1 - 2 * k (1 / 2)) hr
    rw [h1, h2]
    have e1 := hkL' r (hsub hr)
    have e2 : deriv (deriv h) r + (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv h r -
        (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * h r = 0 := hhL r hr
    linear_combination e1 + (1 - 2 * k (1 / 2)) * e2
  have hm0 : k 0 + (1 - 2 * k (1 / 2)) * h 0 = 0 := by rw [hk0, hh0]; ring
  have hmhalf : k (1 / 2) + (1 - 2 * k (1 / 2)) * h (1 / 2) = 1 / 2 := by rw [hhhalf]; ring
  intro r hr
  have e1 : k r + (1 - 2 * k (1 / 2)) * h r = h r :=
    huniq (fun x => k x + (1 - 2 * k (1 / 2)) * h x) hmc hms hmL hm0 hmhalf r hr
  linear_combination e1

/-- Uniqueness of the normalized problem for `γ > 1`. -/
theorem section7_ode_hom_uniq_gt (hODE : radial_ode_statement) {n : ℕ} (hn : 2 ≤ n) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 1 < γ) {h : ℝ → ℝ} (hnorm : t7_ode_normalized n ε γ h) :
    ∀ m : ℝ → ℝ, ContinuousOn m (Set.Icc 0 (1 / 2)) →
      ContDiffOn ℝ ∞ m (Set.Ioc 0 (1 / 2)) →
      (∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), deriv (deriv m) r +
        (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv m r -
        (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * m r = 0) →
      m 0 = 0 → m (1 / 2) = 1 / 2 → ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), m r = h r := by
  obtain ⟨C, -, hall⟩ := hODE n hn ε hε
  obtain ⟨h₀, -, -, -, -, -, huniq, -, -⟩ := hall γ hγ
  obtain ⟨hhc, hhs, hhL, hh0, hhhalf⟩ := hnorm
  intro m hmc hms hmL hm0 hmh r hr
  exact (huniq m hmc hms hmL hm0 hmh hr).trans (huniq h hhc hhs hhL hh0 hhhalf hr).symm

/-- Uniqueness of the normalized problem for `γ = 1` (`h = r`). -/
theorem section7_ode_hom_uniq_eq (hCODE : critical_radial_ode_statement) {n : ℕ} (hn : 2 ≤ n)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : γ = 1) {h : ℝ → ℝ} (hnorm : t7_ode_normalized n ε γ h) :
    ∀ m : ℝ → ℝ, ContinuousOn m (Set.Icc 0 (1 / 2)) →
      ContDiffOn ℝ ∞ m (Set.Ioc 0 (1 / 2)) →
      (∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), deriv (deriv m) r +
        (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv m r -
        (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * m r = 0) →
      m 0 = 0 → m (1 / 2) = 1 / 2 → ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), m r = h r := by
  have h21 : (2 : ℝ) / γ = 2 := by rw [hγ, div_one]
  obtain ⟨-, -, -, -, -, huniq⟩ := hCODE n hn ε hε
  obtain ⟨hhc, hhs, hhL, hh0, hhhalf⟩ := hnorm
  intro m hmc hms hmL hm0 hmh r hr
  have e1 : m r = r :=
    huniq m hmc hms (fun x hx => by have e := hmL x hx; rw [h21] at e; exact e) hm0 hmh hr
  have e2 : h r = r :=
    huniq h hhc hhs
      (fun x hx => by
        have e : deriv (deriv h) x + (((n : ℝ) - 2) / x + 2 * x / (ε + x ^ 2)) * deriv h x -
            (((n : ℝ) - 2) / x ^ 2 + (2 / γ) * (1 / (ε + x ^ 2))) * h x = 0 := hhL x hx
        rw [h21] at e
        exact e) hh0 hhhalf hr
  rw [e1, e2]

/-- **Homogeneous radial ODE** (`t7_ode_homogeneous_statement`). -/
theorem section7_ode_homogeneous : t7_ode_homogeneous_statement := by
  intro hODE hCODE n hn ε γ hε hγ ρ c k h κ₀ hnorm hkc hk0 hint
  rcases eq_or_lt_of_le hγ with hγ1 | hγ1
  · exact section7_ode_hom_core hn hε hnorm hkc hk0 hint
      (section7_ode_hom_uniq_eq hCODE hn hε hγ1.symm hnorm)
  · exact section7_ode_hom_core hn hε hnorm hkc hk0 hint
      (section7_ode_hom_uniq_gt hODE hn hε hγ1 hnorm)

end PaperFormalization.Internal

end
