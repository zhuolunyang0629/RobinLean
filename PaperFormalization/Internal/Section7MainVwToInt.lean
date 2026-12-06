module

public import PaperFormalization.Internal.Section7MainStatementsRadial
public import PaperFormalization.Internal.Section7MainVwCore
public import PaperFormalization.Internal.Section7MainVwData

/-! # Theorem 1.2, radial equation: very weak ⇒ integrated first-mode equation (Section7MainVwToInt)

Proof of `t7_vw_to_int_statement`. The data of `t7_radial_vw` (`ρ = r^{n−2}(ε+r²)` smooth and
positive on `(0,R)`, `V` continuous, `A`, `H` measurable with continuous bounds) make
`J = ρcV − ρ′A + ρH − (s₁/γ)ρ r/(ε+r²)` locally integrable on `(0,R)`, and the very weak identity becomes
`∫ V (ρψ′)′ = ∫ (Jψ − ρAψ′)` (`section7_vw_weak_reduce`); `section7_vw_int_core` gives the integrated form. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

/-- The very weak first-mode radial equation implies its integrated form. -/
theorem section7_vw_to_int : t7_vw_to_int_statement := by
  intro n hn R ε γ C β s₁ V A H hR hε hγ hvw
  obtain ⟨hVc, hV0, hbd, hAm, hHm, hw⟩ := hvw
  let ρ : ℝ → ℝ := fun r => r ^ (n - 2) * (ε + r ^ 2)
  let c : ℝ → ℝ := fun r => ((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))
  let K : ℝ → ℝ := fun r => (s₁ / γ) * ρ r * (r / (ε + r ^ 2))
  let J : ℝ → ℝ := fun r => ρ r * c r * V r - deriv ρ r * A r + ρ r * H r - K r
  have hρ : ContDiff ℝ ∞ ρ := section7_vw_rho_contDiff n ε
  have hρpos : ∀ x ∈ Ioo 0 R, 0 < ρ x := section7_vw_rho_pos n hε
  have hc : ContinuousOn c (Ioo 0 R) := section7_vw_c_continuousOn n hε
  have hK : ContinuousOn K (Ioo 0 R) := section7_vw_K_continuousOn hρ.continuous (s₁ / γ) hε
  have hVo : ContinuousOn V (Ioo 0 R) := hVc.mono Ioo_subset_Ico_self
  have hA := section7_vw_locInt_of_bound (g := fun r => C * r) hAm (by fun_prop)
    (fun r hr => (hbd r hr).2.1)
  have hH := section7_vw_locInt_of_bound hHm (section7_vw_Hbound_continuousOn (C := C) (β := β) hε)
    (fun r hr => (hbd r hr).2.2)
  have hJ : ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R, IntervalIntegrable J volume a b :=
    section7_vw_J_locInt hρ hc hVo hK hA hH
  have hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 R →
      ∫ x in Ioo 0 R, V x * deriv (fun r => ρ r * deriv ψ r) x =
        ∫ x in Ioo 0 R, (J x * ψ x - ρ x * A x * deriv ψ x) := fun ψ hψ hψc hψs =>
    section7_vw_weak_reduce (H := H) (K := K) hρ hc hVo hA hJ (fun _ => rfl) hψ hψc hψs
      (hw ψ hψ hψc hψs)
  obtain ⟨κ₀, h1, h2⟩ := section7_vw_int_core hR hρ hρpos hVo hA hJ hweak
  dsimp only [t7_radial_int]
  exact ⟨hVc, hV0, hbd, hJ, κ₀, h1, h2⟩

end PaperFormalization.Internal

end
