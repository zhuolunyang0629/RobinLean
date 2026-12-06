module

public import PaperFormalization.Internal.Section7MainOdeHom
public import PaperFormalization.Internal.Section7MainOdeQuasi
public import PaperFormalization.Internal.Section7MainOdeExtend
public import PaperFormalization.Internal.Section7MainOdeSuperHom

/-! # Theorem 1.2, supercritical radial ODE: `|V − C₁(ε) h| ≤ C₂ r^{1+min(α,β)}` (Section7MainOdeSuper)

The supercritical radial ODE (`t7_ode_super_statement`, and the wrapper `t7_ode_super_of_hom_statement`).
Route: `V = 𝒜 + q + k` with `𝒜 = ∫₀ A` (`|𝒜| ≤ C r²/2`), `q` the reduction-of-order particular solution built
on the extension of `h` to `(0,1)`, and `k` a solution of the integrated homogeneous equation on
`(0,1)` with `k(0) = 0`, hence `k = 2k(1/2) h` on `[0,1/2]` by the homogeneous-case core and the uniqueness
(`radial_ode_statement`; the homogeneous radial ODE itself is not needed, its `γ > 1` branch is re-run from `radial_ode_statement`).
`C₂ = C/2 + 2nCK + CK/β² + 1`, `K` the quasi-monotonicity constant of `h(r)/r` (after `γ`, before `ε`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

theorem section7_ode_super_core (hODE : radial_ode_statement) {n : ℕ} (hn : 2 ≤ n)
    {γ C β ε K κ₀ : ℝ} (hγ : 1 < γ) (hC : 0 ≤ C) (hβ : 0 < β) (hβ1 : β ≤ 1) (hε : 0 < ε)
    (hK1 : 1 ≤ K) {ρ c J V A H h : ℝ → ℝ}
    (hρ : ρ = fun r => r ^ (n - 2) * (ε + r ^ 2))
    (hc : c = fun r => ((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2)))
    (hJd : J = fun r => ρ r * c r * V r - deriv ρ r * A r + ρ r * H r -
      0 / γ * ρ r * (r / (ε + r ^ 2)))
    (hVc : ContinuousOn V (Set.Ico 0 1)) (hV0 : V 0 = 0)
    (hbd : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      |V r| ≤ C ∧ |A r| ≤ C * r ∧ |H r| ≤ C + C * r ^ (1 + β) / (ε + r ^ 2))
    (hJ : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable J volume a b)
    (hI : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun τ => A τ + (κ₀ + ∫ σ in (1 / 2 : ℝ)..τ, J σ) / ρ τ) volume a b)
    (hVeq : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      V b - V a = ∫ τ in a..b, (A τ + (κ₀ + ∫ σ in (1 / 2 : ℝ)..τ, J σ) / ρ τ))
    (hnorm : t7_ode_normalized n ε γ h)
    (hK : t7_ode_normalized n ε γ h →
      (∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), r < h r ∧ h r < r ^ t7alpha n γ) →
      ∀ s r : ℝ, 0 < s → s ≤ r → r ≤ 1 / 2 → h r * s ≤ K * (h s * r)) :
    ∃ C₁ : ℝ, ∀ r ∈ Set.Ioc 0 (1 / 2 : ℝ), |V r - C₁ * h r| ≤
      (C / 2 + K * (2 * n * C) + K * (C / β ^ 2) + 1) * r ^ (1 + min (t7alpha n γ) β) := by
  obtain ⟨C', -, hall⟩ := hODE n hn ε hε
  obtain ⟨h₀, -, -, -, -, -, huniq, hb0, hmono0⟩ := hall γ hγ
  have hnorm' := hnorm
  obtain ⟨hhc, hhs, hhL, hh0, hhhalf⟩ := hnorm'
  have heq0 : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), h r = h₀ r := fun r hr =>
    huniq h hhc hhs hhL hh0 hhhalf hr
  have hlu : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), r < h r ∧ h r < r ^ t7alpha n γ := by
    intro r hr
    rw [heq0 r ⟨hr.1.le, hr.2.le⟩]
    exact ⟨(hb0 r hr).1, lt_of_lt_of_le (hb0 r hr).2 (min_le_right _ _)⟩
  have hmono : MonotoneOn h (Set.Icc 0 (1 / 2)) := fun x hx y hy hxy => by
    rw [heq0 x hx, heq0 y hy]; exact hmono0.monotoneOn hx hy hxy
  have hquasi := hK hnorm hlu
  obtain ⟨e, hec, hes, heL, he0, hepos, heqh⟩ := section7_ode_extend hODE n hn hε hγ hnorm
  obtain ⟨𝒜, f, h𝒜c, h𝒜0, h𝒜b, hUeq, hρf, hfab, hfb⟩ :=
    section7_ode_super_forcing hn hγ.le hC hε hρ hc hJd hVc (fun r hr => (hbd r hr).2) hJ hI hVeq
  obtain ⟨q, κ₁, hqc, hq0, hkeq, hqb⟩ := section7_ode_super_hom (U := fun r => V r - 𝒜 r)
    hn hC hβ hε hK1 hρ hc (hVc.sub h𝒜c) hUeq hJ hρf hfab hfb hec hes heL he0 hepos heqh
    hmono (fun x hx hx2 => by
      rcases eq_or_lt_of_le hx2 with h2 | h2
      · rw [h2, hhhalf]
      · exact (hlu x ⟨hx, h2⟩).1.le) hquasi
  have hρr : ∀ r, ρ r = r ^ (n - 2) * (ε + r ^ 2) := fun r => by rw [hρ]
  have hcr : ∀ r, c r = ((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2)) := fun r => by rw [hc]
  have hkc : ContinuousOn (fun r => V r - 𝒜 r - q r) (Set.Ico 0 1) := (hVc.sub h𝒜c).sub hqc
  have hk0 : V 0 - 𝒜 0 - q 0 = 0 := by rw [hV0, h𝒜0, hq0]; ring
  have hkint : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      (V b - 𝒜 b - q b) - (V a - 𝒜 a - q a) = ∫ τ in a..b, (κ₁ + ∫ σ in (1 / 2 : ℝ)..τ,
        σ ^ (n - 2) * (ε + σ ^ 2) * (((n : ℝ) - 2) / σ ^ 2 + (2 / γ) * (1 / (ε + σ ^ 2))) *
          (V σ - 𝒜 σ - q σ)) / (τ ^ (n - 2) * (ε + τ ^ 2)) := by
    intro a ha b hb
    have := hkeq a ha b hb
    simp only [hρr, hcr] at this
    exact this
  have hhom := section7_ode_hom_core (k := fun r => V r - 𝒜 r - q r) hn hε hnorm hkc hk0 hkint
    (section7_ode_hom_uniq_gt hODE hn hε hγ hnorm)
  refine ⟨2 * (V (1 / 2) - 𝒜 (1 / 2) - q (1 / 2)), fun r hr => ?_⟩
  have hk : V r - 𝒜 r - q r = 2 * (V (1 / 2) - 𝒜 (1 / 2) - q (1 / 2)) * h r :=
    hhom r ⟨hr.1.le, hr.2⟩
  have hrO : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, by linarith [hr.2]⟩
  have hA := h𝒜b r hrO
  have hQ := hqb r hr
  have hVr : V r - 2 * (V (1 / 2) - 𝒜 (1 / 2) - q (1 / 2)) * h r = 𝒜 r + q r := by linarith
  rw [hVr]
  have hr1 : r ≤ 1 := by linarith [hr.2]
  have hmin := min_le_right (t7alpha n γ) β
  have h2 : r ^ 2 ≤ r ^ (1 + min (t7alpha n γ) β) := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge hr.1 hr1 (by linarith)
  have h3 : r ^ (1 + β) ≤ r ^ (1 + min (t7alpha n γ) β) :=
    Real.rpow_le_rpow_of_exponent_ge hr.1 hr1 (by linarith)
  have hp0 : 0 ≤ r ^ (1 + min (t7alpha n γ) β) := Real.rpow_nonneg hr.1.le _
  have hK0 : 0 ≤ K := by linarith
  have hb2 : 0 ≤ C / β ^ 2 := by positivity
  have hnC : 0 ≤ 2 * (n : ℝ) * C := by positivity
  calc |𝒜 r + q r| ≤ |𝒜 r| + |q r| := abs_add_le _ _
    _ ≤ C * r ^ 2 / 2 + K * (2 * n * C * r ^ 2 + C / β ^ 2 * r ^ (1 + β)) := add_le_add hA hQ
    _ ≤ (C / 2 + K * (2 * n * C) + K * (C / β ^ 2) + 1) * r ^ (1 + min (t7alpha n γ) β) := by
        nlinarith [mul_le_mul_of_nonneg_left h2 hC,
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hK0 hnC),
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hK0 hb2)]

/-- **Supercritical radial ODE** (`t7_ode_super_statement`). -/
theorem section7_ode_super : t7_ode_super_statement := by
  intro hODE hODEB n hn γ hγ C β hC hβ hβ1
  obtain ⟨K, hK1, hK⟩ := section7_ode_quasi hODEB n hn hγ
  have hK0 : 0 ≤ K := by linarith
  refine ⟨C / 2 + K * (2 * n * C) + K * (C / β ^ 2) + 1, by positivity, ?_⟩
  intro ε hε hε4 V A H hint h hnorm
  obtain ⟨hVc, hV0, hbd, hJ, κ₀, hI, hVeq⟩ := hint
  exact section7_ode_super_core hODE hn hγ hC hβ hβ1 hε hK1 rfl rfl rfl hVc hV0 hbd hJ hI hVeq
    hnorm (hK ε hε hε4 h)

/-- **Supercritical radial ODE** in implication form (`t7_ode_super_of_hom_statement`); the homogeneous case is not used. -/
theorem section7_ode_super_of_hom : t7_ode_super_of_hom_statement := fun _ => section7_ode_super

end PaperFormalization.Internal

end
