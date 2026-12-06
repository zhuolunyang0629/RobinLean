module

public import PaperFormalization.Internal.Section7MainVwConst
public import PaperFormalization.Internal.Section7MainVwIdent

/-! # Theorem 1.2, radial equation: very weak ⇒ integrated, abstract form (Section7MainVwCore)

If `∫ V (ρψ′)′ = ∫ (Jψ − ρAψ′)` for every test function `ψ` supported in `(0,R)`
(`ρ` smooth and positive on `(0,R)`, `V` continuous, `A`, `J` locally integrable), then
`V b − V a = ∫ₐᵇ (A + (κ₀ + ∫_{R/2} J)/ρ)` for a constant `κ₀`: `D = V − Ṽ` satisfies `∫ D (ρψ′)′ = 0`
(`section7_vw_ident`), hence `D = κ + μ ∫_{R/2} 1/ρ` (`section7_vw_const`), and `κ₀ = μ`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

theorem section7_vw_int_core {R : ℝ} (hR : 0 < R) {ρ V A J : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρpos : ∀ x ∈ Ioo 0 R, 0 < ρ x) (hVc : ContinuousOn V (Ioo 0 R))
    (hA : ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R, IntervalIntegrable A volume a b)
    (hJ : ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R, IntervalIntegrable J volume a b)
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 R →
      ∫ x in Ioo 0 R, V x * deriv (fun r => ρ r * deriv ψ r) x =
        ∫ x in Ioo 0 R, (J x * ψ x - ρ x * A x * deriv ψ x)) :
    ∃ κ₀ : ℝ,
      (∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R,
        IntervalIntegrable (fun τ => A τ + (κ₀ + ∫ σ in (R / 2)..τ, J σ) / ρ τ) volume a b) ∧
      ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R,
        V b - V a = ∫ τ in a..b, (A τ + (κ₀ + ∫ σ in (R / 2)..τ, J σ) / ρ τ) := by
  have hR2 : R / 2 ∈ Ioo 0 R := ⟨by linarith, by linarith⟩
  have hρc : ContinuousOn ρ (Ioo 0 R) := hρ.continuous.continuousOn
  have hPc : ContinuousOn (fun σ => ∫ t in (R / 2)..σ, J t) (Ioo 0 R) :=
    section7_vw_primitive_continuousOn hR2 hJ
  have hQc : ContinuousOn (fun σ => (∫ t in (R / 2)..σ, J t) / ρ σ) (Ioo 0 R) :=
    hPc.div hρc (fun x hx => (hρpos x hx).ne')
  have hW : ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R,
      IntervalIntegrable (fun σ => A σ + (∫ t in (R / 2)..σ, J t) / ρ σ) volume a b :=
    fun a ha b hb => (hA a ha b hb).add (section7_vw_locInt_of_continuousOn hQc a ha b hb)
  have hVtc := section7_vw_primitive_continuousOn hR2 hW
  have hρi : ContinuousOn (fun σ => (ρ σ)⁻¹) (Ioo 0 R) :=
    hρc.inv₀ (fun x hx => (hρpos x hx).ne')
  have hI := section7_vw_locInt_of_continuousOn hρi
  obtain ⟨μ, κ, hD⟩ := section7_vw_const
    (D := fun x => V x - ∫ σ in (R / 2)..x, (A σ + (∫ t in (R / 2)..σ, J t) / ρ σ)) hR hρ hρpos
    (hVc.sub hVtc)
    (section7_vw_ident hR hρ hρpos hVc hA hJ hweak)
  have hfun : (fun τ => A τ + (μ + ∫ σ in (R / 2)..τ, J σ) / ρ τ) =
      fun τ => (A τ + (∫ t in (R / 2)..τ, J t) / ρ τ) + μ * (ρ τ)⁻¹ := by
    funext τ
    ring
  refine ⟨μ, fun a ha b hb => ?_, fun a ha b hb => ?_⟩
  · rw [hfun]
    exact (hW a ha b hb).add ((hI a ha b hb).const_mul μ)
  · rw [hfun, intervalIntegral.integral_add (hW a ha b hb) ((hI a ha b hb).const_mul μ),
      intervalIntegral.integral_const_mul]
    have hDa := hD a ha
    have hDb := hD b hb
    have e1 := intervalIntegral.integral_interval_sub_left (hW _ hR2 _ hb) (hW _ hR2 _ ha)
    have e2 := intervalIntegral.integral_interval_sub_left (hI _ hR2 _ hb) (hI _ hR2 _ ha)
    linear_combination hDb - hDa + e1 + μ * e2

end PaperFormalization.Internal

end
