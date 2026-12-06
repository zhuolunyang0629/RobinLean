module

public import PaperFormalization.Internal.Section7MainVwTest

/-! # Theorem 1.2, radial equation: weighted du Bois-Reymond lemma (Section7MainVwConst)

If `D` is continuous on `(0,R)` and `∫ D (ρψ′)′ = 0` for every test function `ψ`
supported in `(0,R)`, then `D = κ + μ ∫_{R/2} 1/ρ` on `(0,R)`. Proof: with a bump `b`, `∫ b = 1`, and
`μ₀ = ∫ D (ρb)′`, the function `E = D + μ₀ G` (`G = ∫_{R/2} 1/ρ`) has `∫ E χ′ = 0` for all test functions `χ`;
the interval du Bois-Reymond lemma (`ae_const_of_interval_weak_derivative_zero`) on subintervals containing
`R/2` and continuity give `E = E(R/2)`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

/-- A continuous function on `(0,R)` with `∫ E χ′ = 0` for every test function `χ` supported in `(0,R)`
is constant on `(0,R)`. -/
theorem section7_vw_const_on {R a b : ℝ} {E : ℝ → ℝ} (hab : a < b) (hsub : Icc a b ⊆ Ioo 0 R)
    (hEc : ContinuousOn E (Ioo 0 R))
    (hE : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo 0 R →
      ∫ x in Ioo 0 R, E x * deriv χ x = 0) :
    ∃ c : ℝ, ∀ x ∈ Ioo a b, E x = c := by
  have hzero : ∀ η : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤,
      (∫ x, (TestFunction.lineDerivCLM ℝ 1 η : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) x * E x) = 0 := by
    intro η
    simp_rw [testFunction_lineDeriv_one]
    have hηs : tsupport η ⊆ Ioo 0 R := η.tsupport_subset.trans (Ioo_subset_Icc_self.trans hsub)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 R) (fun x hx => by
      rw [(section7_vw_zero_off (ρ := E) (fun h => hx (hηs h))).2.1, zero_mul])]
    exact (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)).trans
      (hE η η.contDiff η.hasCompactSupport hηs)
  obtain ⟨c, hc⟩ := ae_const_of_interval_weak_derivative_zero hab
    ((hEc.mono hsub).integrableOn_Icc.mono_set Ioo_subset_Icc_self) hzero
  exact ⟨c, Measure.eqOn_open_of_ae_eq hc isOpen_Ioo (hEc.mono (Ioo_subset_Icc_self.trans hsub))
    continuousOn_const⟩

theorem section7_vw_const_of_weak {R : ℝ} {E : ℝ → ℝ} (hEc : ContinuousOn E (Ioo 0 R))
    (hE : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo 0 R →
      ∫ x in Ioo 0 R, E x * deriv χ x = 0) :
    ∀ τ ∈ Ioo 0 R, E τ = E (R / 2) := by
  intro τ hτ
  have h1 := min_le_left τ (R / 2)
  have h2 := min_le_right τ (R / 2)
  have h3 := le_max_left τ (R / 2)
  have h4 := le_max_right τ (R / 2)
  have h5 : 0 < min τ (R / 2) := lt_min hτ.1 (by linarith [hτ.1, hτ.2])
  have h6 : max τ (R / 2) < R := max_lt hτ.2 (by linarith [hτ.1, hτ.2])
  have hab : min τ (R / 2) / 2 < (max τ (R / 2) + R) / 2 := by linarith
  have hsub : Icc (min τ (R / 2) / 2) ((max τ (R / 2) + R) / 2) ⊆ Ioo 0 R := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨c, hc⟩ := section7_vw_const_on hab hsub hEc hE
  rw [hc τ ⟨by linarith, by linarith⟩, hc (R / 2) ⟨by linarith, by linarith⟩]

/-- Weighted du Bois-Reymond lemma on `(0,R)`. -/
theorem section7_vw_const {R : ℝ} (hR : 0 < R) {ρ D : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρpos : ∀ x ∈ Ioo 0 R, 0 < ρ x) (hDc : ContinuousOn D (Ioo 0 R))
    (hD : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 R →
      ∫ x in Ioo 0 R, D x * deriv (fun r => ρ r * deriv ψ r) x = 0) :
    ∃ μ κ : ℝ, ∀ τ ∈ Ioo 0 R, D τ = κ + μ * ∫ σ in (R / 2)..τ, (ρ σ)⁻¹ := by
  obtain ⟨b, hb1⟩ := exists_interval_test_integral_one hR
  have hbs : tsupport b ⊆ Ioo 0 R := b.tsupport_subset
  set μ₀ := ∫ x in Ioo 0 R, D x * deriv (fun r => ρ r * b r) x with hμ₀
  have hR2 : R / 2 ∈ Ioo 0 R := ⟨by linarith, by linarith⟩
  have hρc : ContinuousOn ρ (Ioo 0 R) := hρ.continuous.continuousOn
  have hρi : ContinuousOn (fun σ => (ρ σ)⁻¹) (Ioo 0 R) :=
    hρc.inv₀ (fun x hx => (hρpos x hx).ne')
  have hGc : ContinuousOn (fun τ => ∫ σ in (R / 2)..τ, (ρ σ)⁻¹) (Ioo 0 R) :=
    section7_vw_primitive_continuousOn hR2 (section7_vw_locInt_of_continuousOn hρi)
  have hEc : ContinuousOn (fun x => D x + μ₀ * ∫ σ in (R / 2)..x, (ρ σ)⁻¹) (Ioo 0 R) :=
    hDc.add (continuousOn_const.mul hGc)
  have hE := section7_vw_const_of_weak hEc (fun χ hχ hχc hχs => by
    have h1 := section7_vw_test_pair hρ hρpos hDc hD hχ hχc hχs b.contDiff b.hasCompactSupport
      hbs hb1
    have h2 := section7_vw_test_G hR hρc hρpos hχ hχc hχs
    have hi1 : IntegrableOn (fun x => D x * deriv χ x) (Ioo 0 R) :=
      section7_vw_integrableOn_mul (section7_vw_locInt_of_continuousOn hDc)
        (hχ.continuous_deriv (by simp)) hχc.deriv ((tsupport_deriv_subset).trans hχs)
    have hi2 : IntegrableOn (fun x => (∫ σ in (R / 2)..x, (ρ σ)⁻¹) * deriv χ x) (Ioo 0 R) :=
      section7_vw_integrableOn_mul (section7_vw_locInt_of_continuousOn hGc)
        (hχ.continuous_deriv (by simp)) hχc.deriv ((tsupport_deriv_subset).trans hχs)
    have h3 : (fun x => (D x + μ₀ * ∫ σ in (R / 2)..x, (ρ σ)⁻¹) * deriv χ x) =
        fun x => D x * deriv χ x + μ₀ * ((∫ σ in (R / 2)..x, (ρ σ)⁻¹) * deriv χ x) := by
      funext x
      ring
    rw [h3, integral_add hi1 (hi2.const_mul μ₀), integral_const_mul, h1, h2]
    ring)
  refine ⟨-μ₀, D (R / 2), fun τ hτ => ?_⟩
  have h := hE τ hτ
  simp only [intervalIntegral.integral_same, mul_zero, add_zero] at h
  linarith

end PaperFormalization.Internal

end
