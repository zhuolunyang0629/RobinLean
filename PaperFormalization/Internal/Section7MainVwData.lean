module

public import PaperFormalization.Internal.Section7MainVwIdent
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Theorem 1.2, radial equation: regularity of the data (Section7MainVwData)

Regularity of `ρ = r^{n−2}(ε+r²)`, `c = (n−2)/r² + (2/γ)/(ε+r²)` and of the bounds
in `t7_radial_vw` on `(0,R)`; local integrability of `J = ρcV − ρ′A + ρH − K`; and the reduction of the very weak
identity of `t7_radial_vw` to `∫ V (ρψ′)′ = ∫ (Jψ − ρAψ′)`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

theorem section7_vw_rho_contDiff (n : ℕ) (ε : ℝ) :
    ContDiff ℝ ∞ (fun r : ℝ => r ^ (n - 2) * (ε + r ^ 2)) := by
  fun_prop

theorem section7_vw_rho_pos (n : ℕ) {ε R : ℝ} (hε : 0 < ε) :
    ∀ x ∈ Ioo 0 R, 0 < x ^ (n - 2) * (ε + x ^ 2) := fun x hx => by
  have := hx.1
  positivity

theorem section7_vw_c_continuousOn (n : ℕ) {ε γ R : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun r : ℝ => ((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) (Ioo 0 R) := by
  intro x hx
  have hx0 : 0 < x := hx.1
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

theorem section7_vw_K_continuousOn {ρ : ℝ → ℝ} (hρ : Continuous ρ) {ε R : ℝ} (s : ℝ) (hε : 0 < ε) :
    ContinuousOn (fun r : ℝ => s * ρ r * (r / (ε + r ^ 2))) (Ioo 0 R) := by
  intro x _
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

theorem section7_vw_Hbound_continuousOn {ε C β R : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun r : ℝ => C + C * r ^ (1 + β) / (ε + r ^ 2)) (Ioo 0 R) := by
  intro x hx
  have h1 : ContinuousAt (fun r : ℝ => r ^ (1 + β)) x :=
    Real.continuousAt_rpow_const x (1 + β) (Or.inl hx.1.ne')
  apply ContinuousAt.continuousWithinAt
  exact continuousAt_const.add ((continuousAt_const.mul h1).div (by fun_prop) (by positivity))

/-- `J = ρcV − ρ′A + ρH − K` is integrable on every `[a,b] ⊆ (0,R)`. -/
theorem section7_vw_J_locInt {R : ℝ} {ρ c V A H K : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : ContinuousOn c (Ioo 0 R)) (hV : ContinuousOn V (Ioo 0 R)) (hK : ContinuousOn K (Ioo 0 R))
    (hA : ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R, IntervalIntegrable A volume a b)
    (hH : ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R, IntervalIntegrable H volume a b) :
    ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R,
      IntervalIntegrable (fun r => ρ r * c r * V r - deriv ρ r * A r + ρ r * H r - K r) volume a b := by
  intro a ha b hb
  have hρc : ContinuousOn ρ (Ioo 0 R) := hρ.continuous.continuousOn
  have hρ'c : ContinuousOn (deriv ρ) (Ioo 0 R) := (hρ.continuous_deriv (by simp)).continuousOn
  exact (((section7_vw_locInt_of_continuousOn ((hρc.mul hc).mul hV) a ha b hb).sub
    (section7_vw_locInt_mul hρ'c hA a ha b hb)).add (section7_vw_locInt_mul hρc hH a ha b hb)).sub
    (section7_vw_locInt_of_continuousOn hK a ha b hb)

/-- The very weak identity of `t7_radial_vw` in the reduced form `∫ V (ρψ′)′ = ∫ (Jψ − ρAψ′)`. -/
theorem section7_vw_weak_reduce {R : ℝ} {ρ c V A H K J : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : ContinuousOn c (Ioo 0 R)) (hV : ContinuousOn V (Ioo 0 R))
    (hA : ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R, IntervalIntegrable A volume a b)
    (hJl : ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R, IntervalIntegrable J volume a b)
    (hJ : ∀ r, J r = ρ r * c r * V r - deriv ρ r * A r + ρ r * H r - K r)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ioo 0 R)
    (hw : ∫ r in Ioo 0 R, V r * (deriv (fun r => ρ r * deriv ψ r) r - ρ r * c r * ψ r) =
      ∫ r in Ioo 0 R, (-(ρ r * A r * deriv ψ r) - deriv ρ r * A r * ψ r + ρ r * H r * ψ r -
        K r * ψ r)) :
    ∫ x in Ioo 0 R, V x * deriv (fun r => ρ r * deriv ψ r) x =
      ∫ x in Ioo 0 R, (J x * ψ x - ρ x * A x * deriv ψ x) := by
  have hρc : ContinuousOn ρ (Ioo 0 R) := hρ.continuous.continuousOn
  obtain ⟨hΦ, hΦc, hΦs⟩ := section7_vw_flux (R := R) hρ hψ hψc hψs
  have hψ' : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hψ's : tsupport (deriv ψ) ⊆ Ioo 0 R := tsupport_deriv_subset.trans hψs
  have i1 := section7_vw_integrableOn_mul (section7_vw_locInt_of_continuousOn hV)
    (hΦ.continuous_deriv (by simp)) hΦc.deriv (tsupport_deriv_subset.trans hΦs)
  have i2 := section7_vw_integrableOn_mul hJl hψ.continuous hψc hψs
  have i3 : IntegrableOn (fun x => ρ x * c x * V x * ψ x) (Ioo 0 R) :=
    section7_vw_integrableOn_mul (f := fun x => ρ x * c x * V x)
      (section7_vw_locInt_of_continuousOn ((hρc.mul hc).mul hV)) hψ.continuous hψc hψs
  have i4 := section7_vw_integrableOn_mul (section7_vw_locInt_mul hρc hA) hψ' hψc.deriv hψ's
  have e1 : (fun r => V r * (deriv (fun r => ρ r * deriv ψ r) r - ρ r * c r * ψ r)) =
      fun r => V r * deriv (fun r => ρ r * deriv ψ r) r - ρ r * c r * V r * ψ r := by
    funext r
    ring
  have e2 : (fun r => -(ρ r * A r * deriv ψ r) - deriv ρ r * A r * ψ r + ρ r * H r * ψ r -
      K r * ψ r) = fun r => (J r * ψ r - ρ r * A r * deriv ψ r) - ρ r * c r * V r * ψ r := by
    funext r
    rw [hJ r]
    ring
  have i24 : IntegrableOn (fun x => J x * ψ x - ρ x * A x * deriv ψ x) (Ioo 0 R) := i2.sub i4
  rw [e1, e2, integral_sub i1 i3, integral_sub i24 i3] at hw
  linarith

end PaperFormalization.Internal

end
