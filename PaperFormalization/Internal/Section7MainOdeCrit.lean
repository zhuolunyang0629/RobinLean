module

public import PaperFormalization.Internal.Section7MainOdeHom
public import PaperFormalization.Internal.Section7MainOdeSuperHom
public import PaperFormalization.Internal.Section7MainOdeCritShift

/-! # Theorem 1.2, critical radial ODE: the critical case `γ = 1` (Section7MainOdeCrit)

The critical radial ODE (`t7_ode_crit_statement`, and the wrapper `t7_ode_crit_of_hom_statement`).
Route: `V = P + 𝒜 + q + k` with `P = −k₁ r (log(ε + r²) − log ε)` the explicit solution of the `s₁`-term
(`Section7MainOdeCritShift`), `𝒜 = ∫₀ A`, `q` the reduction-of-order particular solution built on `h = r`
(quasi-monotonicity constant `K = 1`), and `k = 2k(1/2) r` on `[0,1/2]` (homogeneous-case core with the critical
uniqueness). `C₁` is read off at `r = 1/2`, where the logarithmic profile vanishes; `C₂ = 3C + 3nC + 2C/β² + 1`.
Neither `|s₁| ≤ C` nor `ε < 1/4` is needed. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

theorem section7_ode_crit_core (hCODE : critical_radial_ode_statement) {n : ℕ} (hn : 2 ≤ n)
    {C β ε s₁ κ₀ : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) (hβ1 : β ≤ 1) (hε : 0 < ε)
    {ρ c J V A H : ℝ → ℝ}
    (hρ : ρ = fun r => r ^ (n - 2) * (ε + r ^ 2))
    (hc : c = fun r => ((n : ℝ) - 2) / r ^ 2 + (2 / 1) * (1 / (ε + r ^ 2)))
    (hJd : J = fun r => ρ r * c r * V r - deriv ρ r * A r + ρ r * H r -
      s₁ / 1 * ρ r * (r / (ε + r ^ 2)))
    (hVc : ContinuousOn V (Set.Ico 0 1)) (hV0 : V 0 = 0)
    (hbd : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      |V r| ≤ C ∧ |A r| ≤ C * r ∧ |H r| ≤ C + C * r ^ (1 + β) / (ε + r ^ 2))
    (hJ : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable J volume a b)
    (hI : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun τ => A τ + (κ₀ + ∫ σ in (1 / 2 : ℝ)..τ, J σ) / ρ τ) volume a b)
    (hVeq : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      V b - V a = ∫ τ in a..b, (A τ + (κ₀ + ∫ σ in (1 / 2 : ℝ)..τ, J σ) / ρ τ)) :
    ∃ C₁ : ℝ, |C₁| ≤ 3 * C + 3 * n * C + 2 * (C / β ^ 2) + 1 ∧
      ∀ r ∈ Set.Ioc 0 (1 / 2 : ℝ),
        |V r - C₁ * r - s₁ / (2 * ((n : ℝ) + 1)) * r *
          (Real.log (ε + 1 / 4) - Real.log (ε + r ^ 2))| ≤
          (3 * C + 3 * n * C + 2 * (C / β ^ 2) + 1) * r ^ (1 + β) := by
  obtain ⟨κ₁, hWc, hW0, hJW, hIW, hWeq⟩ :=
    section7_ode_crit_shift hn hε hρ hc hJd hVc hJ hI hVeq
  obtain ⟨𝒜, f, h𝒜c, h𝒜0, h𝒜b, hUeq, hρf, hfab, hfb⟩ :=
    section7_ode_super_forcing (γ := 1) hn le_rfl hC hε hρ hc rfl hWc
      (fun r hr => (hbd r hr).2) hJW hIW hWeq
  have hidL : ∀ r ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv (fun r : ℝ => r)) r +
      (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv (fun r : ℝ => r) r -
      (((n : ℝ) - 2) / r ^ 2 + (2 / 1) * (1 / (ε + r ^ 2))) * r = 0 := by
    intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    have hE : ε + r ^ 2 ≠ 0 := by positivity
    have h1 : deriv (fun r : ℝ => r) = fun _ => (1 : ℝ) := by funext x; simp
    have h2 : deriv (fun _ : ℝ => (1 : ℝ)) r = 0 := by simp
    rw [h1, h2]
    field_simp
    ring
  obtain ⟨q, κ₂, hqc, hq0, hkeq, hqb⟩ := section7_ode_super_hom (e := fun r => r)
    (h := fun r => r) (K := 1)
    (U := fun r => (V r - -(s₁ / (2 * ((n : ℝ) + 1))) * r *
      (Real.log (ε + r ^ 2) - Real.log ε)) - 𝒜 r)
    hn hC hβ hε le_rfl hρ hc (hWc.sub h𝒜c) hUeq hJW hρf hfab hfb continuousOn_id
    contDiff_id.contDiffOn hidL rfl (fun r hr => hr.1) (fun _ _ => rfl)
    (fun _ _ _ _ hxy => hxy) (fun _ _ _ => le_rfl) (fun _ _ _ _ _ => le_of_eq (by ring))
  have hρr : ∀ r, ρ r = r ^ (n - 2) * (ε + r ^ 2) := fun r => by rw [hρ]
  have hcr : ∀ r, c r = ((n : ℝ) - 2) / r ^ 2 + (2 / 1) * (1 / (ε + r ^ 2)) := fun r => by rw [hc]
  have hnid : t7_ode_normalized n ε 1 (fun r => r) := by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hCODE n hn ε hε
    show ContinuousOn (fun r : ℝ => r) (Set.Icc 0 (1 / 2)) ∧
      ContDiffOn ℝ ∞ (fun r : ℝ => r) (Set.Ioc 0 (1 / 2)) ∧
      (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ), deriv (deriv fun r : ℝ => r) r +
        (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv (fun r : ℝ => r) r -
        (((n : ℝ) - 2) / r ^ 2 + (2 / 1) * (1 / (ε + r ^ 2))) * r = 0) ∧
      (fun r : ℝ => r) 0 = 0 ∧ (fun r : ℝ => r) (1 / 2) = 1 / 2
    refine ⟨h1, h2, fun r hr => ?_, h4, h5⟩
    have e := h3 r hr
    rw [div_one]
    exact e
  set K₁ : ℝ := s₁ / (2 * ((n : ℝ) + 1)) with hK₁
  have hkc : ContinuousOn (fun r => (V r - -K₁ * r * (Real.log (ε + r ^ 2) - Real.log ε)) - 𝒜 r -
      q r) (Set.Ico 0 1) := (hWc.sub h𝒜c).sub hqc
  have hk0 : (V 0 - -K₁ * 0 * (Real.log (ε + 0 ^ 2) - Real.log ε)) - 𝒜 0 - q 0 = 0 := by
    rw [hV0, h𝒜0, hq0]; ring
  have hkint : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      ((V b - -K₁ * b * (Real.log (ε + b ^ 2) - Real.log ε)) - 𝒜 b - q b) -
        ((V a - -K₁ * a * (Real.log (ε + a ^ 2) - Real.log ε)) - 𝒜 a - q a) =
      ∫ τ in a..b, (κ₂ + ∫ σ in (1 / 2 : ℝ)..τ,
        σ ^ (n - 2) * (ε + σ ^ 2) * (((n : ℝ) - 2) / σ ^ 2 + (2 / 1) * (1 / (ε + σ ^ 2))) *
          ((V σ - -K₁ * σ * (Real.log (ε + σ ^ 2) - Real.log ε)) - 𝒜 σ - q σ)) /
        (τ ^ (n - 2) * (ε + τ ^ 2)) := by
    intro a ha b hb
    have := hkeq a ha b hb
    simp only [hρr, hcr] at this
    exact this
  have hhom := section7_ode_hom_core (h := fun r => r)
    (k := fun r => (V r - -K₁ * r * (Real.log (ε + r ^ 2) - Real.log ε)) - 𝒜 r - q r)
    hn hε hnid hkc hk0 hkint (section7_ode_hom_uniq_eq hCODE hn hε rfl hnid)
  set C₀ : ℝ := (V (1 / 2) - -K₁ * (1 / 2) * (Real.log (ε + (1 / 2) ^ 2) - Real.log ε)) -
    𝒜 (1 / 2) - q (1 / 2) with hC₀
  have hrep : ∀ r ∈ Set.Ioc 0 (1 / 2 : ℝ),
      V r - (2 * C₀ - K₁ * (Real.log (ε + 1 / 4) - Real.log ε)) * r -
        K₁ * r * (Real.log (ε + 1 / 4) - Real.log (ε + r ^ 2)) = 𝒜 r + q r := by
    intro r hr
    have hk : (V r - -K₁ * r * (Real.log (ε + r ^ 2) - Real.log ε)) - 𝒜 r - q r = 2 * C₀ * r :=
      hhom r ⟨hr.1.le, hr.2⟩
    linear_combination hk
  have hβ0 : 0 ≤ C / β ^ 2 := by positivity
  have hN : 0 ≤ (n : ℝ) * C := by positivity
  refine ⟨2 * C₀ - K₁ * (Real.log (ε + 1 / 4) - Real.log ε), ?_, fun r hr => ?_⟩
  · have hh : (1 / 2 : ℝ) ∈ Set.Ioc 0 (1 / 2 : ℝ) := ⟨by norm_num, le_rfl⟩
    have e := hrep (1 / 2) hh
    have hlog : Real.log (ε + 1 / 4) - Real.log (ε + (1 / 2 : ℝ) ^ 2) = 0 := by norm_num
    rw [hlog, mul_zero, sub_zero] at e
    have hV := (hbd (1 / 2) ⟨by norm_num, by norm_num⟩).1
    have hA := h𝒜b (1 / 2) ⟨by norm_num, by norm_num⟩
    have hQ := hqb (1 / 2) hh
    have hp : (1 / 2 : ℝ) ^ (1 + β) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
    have hp0 : 0 ≤ (1 / 2 : ℝ) ^ (1 + β) := Real.rpow_nonneg (by norm_num) _
    have hQ' : |q (1 / 2)| ≤ (n : ℝ) * C / 2 + C / β ^ 2 := by
      have : C / β ^ 2 * (1 / 2 : ℝ) ^ (1 + β) ≤ C / β ^ 2 := by nlinarith
      nlinarith
    have hC1 : 2 * C₀ - K₁ * (Real.log (ε + 1 / 4) - Real.log ε) =
        2 * (V (1 / 2) - 𝒜 (1 / 2) - q (1 / 2)) := by linarith
    rw [hC1, abs_mul, abs_two]
    have t1 := abs_add_le (V (1 / 2) - 𝒜 (1 / 2)) (-q (1 / 2))
    rw [abs_neg, ← sub_eq_add_neg] at t1
    have t2 := abs_add_le (V (1 / 2)) (-𝒜 (1 / 2))
    rw [abs_neg, ← sub_eq_add_neg] at t2
    nlinarith
  · rw [hrep r hr]
    have hr1 : r ≤ 1 := by linarith [hr.2]
    have hrO : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, by linarith [hr.2]⟩
    have hA := h𝒜b r hrO
    have hQ := hqb r hr
    have h2 : r ^ 2 ≤ r ^ (1 + β) := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge hr.1 hr1 (by linarith)
    have hp0 : 0 ≤ r ^ (1 + β) := Real.rpow_nonneg hr.1.le _
    have hnC : 0 ≤ 2 * (n : ℝ) * C := by positivity
    calc |𝒜 r + q r| ≤ |𝒜 r| + |q r| := abs_add_le _ _
      _ ≤ C * r ^ 2 / 2 + 1 * (2 * n * C * r ^ 2 + C / β ^ 2 * r ^ (1 + β)) := add_le_add hA hQ
      _ ≤ (3 * C + 3 * n * C + 2 * (C / β ^ 2) + 1) * r ^ (1 + β) := by
          nlinarith [mul_le_mul_of_nonneg_left h2 hC, mul_le_mul_of_nonneg_left h2 hnC,
            mul_nonneg hβ0 hp0, mul_nonneg hC hp0, mul_nonneg hN hp0]

/-- **Critical radial ODE** (`t7_ode_crit_statement`). -/
theorem section7_ode_crit : t7_ode_crit_statement := by
  intro hCODE n hn C β hC hβ hβ1
  refine ⟨3 * C + 3 * n * C + 2 * (C / β ^ 2) + 1, by positivity, ?_⟩
  intro ε hε _ V A H s₁ _ hint
  obtain ⟨hVc, hV0, hbd, hJ, κ₀, hI, hVeq⟩ := hint
  exact section7_ode_crit_core hCODE hn hC hβ hβ1 hε rfl rfl rfl hVc hV0 hbd hJ hI hVeq

/-- **Critical radial ODE** in implication form (`t7_ode_crit_of_hom_statement`); the homogeneous case is not used. -/
theorem section7_ode_crit_of_hom : t7_ode_crit_of_hom_statement := fun _ => section7_ode_crit

end PaperFormalization.Internal

end
