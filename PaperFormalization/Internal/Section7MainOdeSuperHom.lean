module

public import PaperFormalization.Internal.Section7MainOdeForcing
public import Mathlib.Tactic.DefEqTransformations

/-! # Theorem 1.2, supercritical radial ODE: the homogeneous remainder and the particular-solution bound (Section7MainOdeSuperHom)

Given `U` with `U b − U a = ∫ₐᵇ (κ₀ + ∫_{1/2}^τ J)/ρ`, `ρ f = J − ρ c U` and the
extension `e` of the normalized solution `h` to `(0,1)`, the particular solution `q = e w` (reduction of order,
`Section7MainOdePart`) makes `U − q` a solution of the integrated homogeneous equation on `(0,1)`, and
`|q(r)| ≤ K (2nC r² + (C/β²) r^{1+β})` on `(0, 1/2]` (quasi-monotonicity constant `K` of `h(r)/r`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

theorem section7_ode_super_hom {n : ℕ} (hn : 2 ≤ n) {γ C β ε K κ₀ : ℝ} (hC : 0 ≤ C)
    (hβ : 0 < β) (hε : 0 < ε) (hK1 : 1 ≤ K) {ρ c J U f e h : ℝ → ℝ}
    (hρ : ρ = fun r => r ^ (n - 2) * (ε + r ^ 2))
    (hc : c = fun r => ((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2)))
    (hUc : ContinuousOn U (Set.Ico 0 1))
    (hUeq : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      U b - U a = ∫ τ in a..b, (κ₀ + ∫ σ in (1 / 2 : ℝ)..τ, J σ) / ρ τ)
    (hJ : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable J volume a b)
    (hρf : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ρ τ * f τ = J τ - ρ τ * c τ * U τ)
    (hfab : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable f volume a b)
    (hfb : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, |f τ| ≤ 2 * n * C + C * τ ^ (1 + β) / (ε + τ ^ 2))
    (hec : ContinuousOn e (Set.Ico 0 1)) (hes : ContDiffOn ℝ ∞ e (Set.Ioo 0 1))
    (heL : ∀ r ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv e) r +
      (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv e r -
      (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * e r = 0)
    (he0 : e 0 = 0) (hepos : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < e r)
    (heqh : Set.EqOn e h (Set.Icc 0 (1 / 2)))
    (hhmono : MonotoneOn h (Set.Icc 0 (1 / 2)))
    (hhge : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → x ≤ h x)
    (hquasi : ∀ s r : ℝ, 0 < s → s ≤ r → r ≤ 1 / 2 → h r * s ≤ K * (h s * r)) :
    ∃ (q : ℝ → ℝ) (κ₁ : ℝ), ContinuousOn q (Set.Ico 0 1) ∧ q 0 = 0 ∧
      (∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1, (U b - q b) - (U a - q a) =
        ∫ τ in a..b, (κ₁ + ∫ σ in (1 / 2 : ℝ)..τ, ρ σ * c σ * (U σ - q σ)) / ρ τ) ∧
      (∀ r ∈ Set.Ioc (0 : ℝ) (1 / 2),
        |q r| ≤ K * (2 * n * C * r ^ 2 + C / β ^ 2 * r ^ (1 + β))) := by
  have hO : IsOpen (Set.Ioo (0 : ℝ) 1) := isOpen_Ioo
  have hOc : (Set.Ioo (0 : ℝ) 1).OrdConnected := Set.ordConnected_Ioo
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hρr : ∀ r, ρ r = r ^ (n - 2) * (ε + r ^ 2) := fun r => by rw [hρ]
  have hcr : ∀ r, c r = ((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2)) := fun r => by rw [hc]
  have hρpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < ρ x := fun x hx => by
    rw [hρr]; have := hx.1; positivity
  have hρs : ContDiffOn ℝ ∞ ρ (Set.Ioo 0 1) := by
    rw [hρ]; exact (section7_ode_rho_contDiff (n - 2) ε).contDiffOn
  have hρc : Continuous ρ := by rw [hρ]; exact (section7_ode_rho_contDiff (n - 2) ε).continuous
  have hcc : ContinuousOn c (Set.Ioo 0 1) := by
    rw [hc]; exact (section7_ode_c_contDiffOn n hε γ).continuousOn.mono Set.Ioo_subset_Ioi_self
  have hlog : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      deriv ρ r / ρ r = ((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2) := fun r hr => by
    rw [hρ]; exact section7_ode_rho_logderiv n hn hε hr.1
  have hK0 : 0 ≤ K := by linarith
  have hM : 0 ≤ 2 * (n : ℝ) * C := by positivity
  have hMε : 0 ≤ 2 * (n : ℝ) * C + C / ε := by positivity
  have hfb1 : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, |f τ| ≤ 2 * n * C + C * τ ^ (β - 1) := by
    intro τ hτ
    have h1 := hfb τ hτ
    rw [mul_div_assoc] at h1
    have h2 := mul_le_mul_of_nonneg_left (section7_ode_pow_frac_le (β := β) hε hτ.1) hC
    linarith
  have hfb2 : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, |f τ| ≤ 2 * n * C + C / ε := by
    intro τ hτ
    have h1 := hfb τ hτ
    rw [mul_div_assoc] at h1
    have h2 := mul_le_mul_of_nonneg_left
      (section7_ode_pow_frac_le' (β := β) hε hβ.le hτ.1 hτ.2.le) hC
    rw [mul_one_div] at h2
    linarith
  have hgm : ∀ τ x : ℝ, 0 < τ → τ ≤ x → x ≤ 1 / 2 → e τ * ρ τ ≤ e x * ρ x := by
    intro τ x hτ hτx hx
    have hτI : τ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hτ.le, hτx.trans hx⟩
    have hxI : x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hτ.le.trans hτx, hx⟩
    have he1 : e τ ≤ e x := by rw [heqh hτI, heqh hxI]; exact hhmono hτI hxI hτx
    have hρ1 : ρ τ ≤ ρ x := by
      rw [hρr, hρr]
      exact mul_le_mul (pow_le_pow_left₀ hτ.le hτx _) (by nlinarith) (by positivity)
        (by have := hτ.trans_le hτx; positivity)
    exact mul_le_mul he1 hρ1 (hρpos τ ⟨hτ, by linarith⟩).le
      (hepos x ⟨by linarith, by linarith⟩).le
  have hege : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → x ≤ e x := by
    intro x hx hx2
    rw [heqh ⟨hx.le, hx2⟩]
    exact hhge x hx hx2
  have hf0 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable f volume 0 s := fun s hs =>
    section7_ode_intervalIntegrable_of_bdd hs.1 (fun a ha => hfab a ⟨ha.1, ha.2.trans hs.2⟩ s hs)
      (fun x hx => hfb2 x ⟨hx.1, lt_of_le_of_lt hx.2 hs.2⟩)
  have hgf : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun τ => e τ * ρ τ * f τ) volume 0 s := by
    intro s hs
    have hsub : Set.uIcc (0 : ℝ) s ⊆ Set.Ico 0 1 := by
      rw [Set.uIcc_of_le hs.1.le]; exact Set.Icc_subset_Ico_right hs.2
    exact (hf0 s hs).continuousOn_mul ((hec.mono hsub).mul hρc.continuousOn)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → ℝ, Y = fun s => ∫ τ in (0 : ℝ)..s, e τ * ρ τ * f τ := ⟨_, rfl⟩
  have hYr : ∀ s, Y s = ∫ τ in (0 : ℝ)..s, e τ * ρ τ * f τ := fun s => by rw [hY]
  have hYc : ContinuousOn Y (Set.Ioo 0 1) := by
    rw [hY]; exact (section7_ode_primitive0_continuousOn hgf).mono Set.Ioo_subset_Ico_self
  have hgnn : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ τ ∈ Set.Ioo 0 s, 0 ≤ e τ * ρ τ := fun s hs hs2 τ hτ =>
    (mul_pos (hepos τ ⟨hτ.1, by linarith [hτ.2]⟩) (hρpos τ ⟨hτ.1, by linarith [hτ.2]⟩)).le
  have hYb : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
      |Y s| ≤ e s * ρ s * (2 * n * C * s + C / β * s ^ β) := by
    intro s hs hs2
    rw [hYr]
    exact section7_ode_Y_bound (g := fun τ => e τ * ρ τ) hβ hs (hgnn s hs hs2)
      (fun τ hτ => hgm τ s hτ.1 hτ.2.le hs2)
      (fun τ hτ => hfb1 τ ⟨hτ.1, by linarith [hτ.2]⟩) (hgf s ⟨hs, by linarith⟩)
  have hYb2 : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
      |Y s| ≤ e s * ρ s * ((2 * n * C + C / ε) * s) := by
    intro s hs hs2
    rw [hYr]
    have := section7_ode_Y_bound (g := fun τ => e τ * ρ τ) (C := 0) (M₀ := 2 * n * C + C / ε)
      hβ hs (hgnn s hs hs2) (fun τ hτ => hgm τ s hτ.1 hτ.2.le hs2)
      (fun τ hτ => by rw [zero_mul, add_zero]; exact hfb2 τ ⟨hτ.1, by linarith [hτ.2]⟩)
      (hgf s ⟨hs, by linarith⟩)
    simpa using this
  have hWc : ContinuousOn (fun σ => Y σ / (e σ * (e σ * ρ σ))) (Set.Ioo 0 1) :=
    hYc.div ((hes.continuousOn).mul ((hes.continuousOn).mul hρc.continuousOn))
      (fun x hx => by have := hepos x hx; have := hρpos x hx; positivity)
  have hWhalf : IntervalIntegrable (fun σ => Y σ / (e σ * (e σ * ρ σ))) volume 0 (1 / 2) := by
    refine section7_ode_intervalIntegrable_of_bdd (M := 2 * n * C + C / ε) (by norm_num)
      (fun a ha => ?_) (fun x hx => ?_)
    · exact (hWc.mono (hOc.uIcc_subset ⟨ha.1, by linarith [ha.2]⟩ hhalf)).intervalIntegrable
    · have hxO : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
      have hex := hepos x hxO
      have hρx := hρpos x hxO
      rw [abs_div, abs_of_pos (show 0 < e x * (e x * ρ x) by positivity),
        div_le_iff₀ (show 0 < e x * (e x * ρ x) by positivity)]
      calc |Y x| ≤ e x * ρ x * ((2 * n * C + C / ε) * x) := hYb2 x hx.1 hx.2
        _ ≤ e x * ρ x * ((2 * n * C + C / ε) * e x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hege x hx.1 hx.2) hMε)
              (by positivity)
        _ = (2 * n * C + C / ε) * (e x * (e x * ρ x)) := by ring
  have hW : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun σ => Y σ / (e σ * (e σ * ρ σ))) volume 0 s := fun s hs =>
    hWhalf.trans (hWc.mono (hOc.uIcc_subset hhalf hs)).intervalIntegrable
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun r => ∫ σ in (0 : ℝ)..r, Y σ / (e σ * (e σ * ρ σ)) :=
    ⟨_, rfl⟩
  have hwr : ∀ r, w r = ∫ σ in (0 : ℝ)..r, Y σ / (e σ * (e σ * ρ σ)) := fun r => by rw [hw]
  have hwc : ContinuousOn w (Set.Ico 0 1) := by
    rw [hw]; exact section7_ode_primitive0_continuousOn hW
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℝ, Ψ = fun τ => ρ τ * deriv e τ * w τ + Y τ / e τ := ⟨_, rfl⟩
  have heL' : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ρ x * deriv (deriv e) x + deriv ρ x * deriv e x = ρ x * c x * e x := by
    intro x hx
    have h1 := heL x hx
    rw [← hlog x hx, ← hcr x] at h1
    have hρx := (hρpos x hx).ne'
    have h3 : ρ x * (deriv ρ x / ρ x * deriv e x) = deriv ρ x * deriv e x := by field_simp
    linear_combination ρ x * h1 - h3
  obtain ⟨hΨc, hqeq, hΨeq⟩ := section7_ode_part_q (Ψ := Ψ) hρs hρpos hes hepos heL' hgf hYr hW hwr
    (fun τ => by rw [hΨ])
  refine ⟨fun r => e r * w r, κ₀ - Ψ (1 / 2), hec.mul hwc, by simp only [he0, zero_mul], ?_, ?_⟩
  · intro a ha b hb
    beta_reduce
    have hsub := hOc.uIcc_subset ha hb
    have e1 := hUeq a ha b hb
    have e2 := hqeq a ha b hb
    have hΦc : ContinuousOn (fun τ => κ₀ + ∫ σ in (1 / 2 : ℝ)..τ, J σ) (Set.Ioo 0 1) :=
      continuousOn_const.add (section7_ode_primitive_continuousOn hhalf hJ)
    have hΦρ : IntervalIntegrable (fun τ => (κ₀ + ∫ σ in (1 / 2 : ℝ)..τ, J σ) / ρ τ) volume a b :=
      ((hΦc.mono hsub).div hρc.continuousOn
        (fun x hx => (hρpos x (hsub hx)).ne')).intervalIntegrable
    have hΨρ : IntervalIntegrable (fun τ => Ψ τ / ρ τ) volume a b :=
      ((hΨc.mono hsub).div hρc.continuousOn
        (fun x hx => (hρpos x (hsub hx)).ne')).intervalIntegrable
    have e3 : (∫ τ in a..b, (κ₀ + ∫ σ in (1 / 2 : ℝ)..τ, J σ) / ρ τ) -
        ∫ τ in a..b, Ψ τ / ρ τ = ∫ τ in a..b, (κ₀ - Ψ (1 / 2) +
          ∫ σ in (1 / 2 : ℝ)..τ, ρ σ * c σ * (U σ - e σ * w σ)) / ρ τ := by
      rw [← intervalIntegral.integral_sub hΦρ hΨρ]
      apply intervalIntegral.integral_congr
      intro τ hτ
      beta_reduce
      have hτO := hsub hτ
      rw [div_sub_div_same]
      congr 1
      have h4 := hΨeq τ hτO
      have hsub2 := hOc.uIcc_subset hhalf hτO
      have hJ2 := hJ (1 / 2) hhalf τ hτO
      have hR : IntervalIntegrable (fun σ => ρ σ * c σ * (e σ * w σ) + ρ σ * f σ) volume (1 / 2) τ :=
        (((hρc.continuousOn.mul (hcc.mono hsub2)).mul
          ((hec.mono (hsub2.trans Set.Ioo_subset_Ico_self)).mul
            (hwc.mono (hsub2.trans Set.Ioo_subset_Ico_self)))).intervalIntegrable).add
          ((hfab (1 / 2) hhalf τ hτO).continuousOn_mul hρc.continuousOn)
      have h5 : (∫ σ in (1 / 2 : ℝ)..τ, J σ) -
          ∫ σ in (1 / 2 : ℝ)..τ, (ρ σ * c σ * (e σ * w σ) + ρ σ * f σ) =
          ∫ σ in (1 / 2 : ℝ)..τ, ρ σ * c σ * (U σ - e σ * w σ) := by
        rw [← intervalIntegral.integral_sub hJ2 hR]
        apply intervalIntegral.integral_congr
        intro σ hσ
        beta_reduce
        have := hρf σ (hsub2 hσ)
        linear_combination (-1 : ℝ) * this
      linarith
    linarith
  · intro r hr
    beta_reduce
    rw [hwr]
    have hr0 := hr.1
    have hr2 := hr.2
    have hrO : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr0, by linarith⟩
    exact section7_ode_q_bound (g := fun s => e s * ρ s) hβ hK0 hr0 hM hC
      (fun s hs => hepos s ⟨hs.1, by linarith [hs.2]⟩)
      (fun s hs => mul_pos (hepos s ⟨hs.1, by linarith [hs.2]⟩) (hρpos s ⟨hs.1, by linarith [hs.2]⟩))
      (hepos r hrO).le
      (fun s hs => by
        rw [heqh ⟨hs.1.le, by linarith [hs.2]⟩, heqh ⟨hr0.le, hr2⟩]
        exact hquasi s r hs.1 hs.2.le hr2)
      (fun s hs => hYb s hs.1 (by linarith [hs.2]))
      (hW r hrO)

end PaperFormalization.Internal

end
