module

public import PaperFormalization.Internal.Section7MainVwIbp

/-! # Theorem 1.2, radial equation: the primitive solves the same very weak identity (Section7MainVwIdent)

If `∫ V (ρψ′)′ = ∫ (Jψ − ρAψ′)` for every test function `ψ` supported in `(0,R)`,
then `D = V − Ṽ`, `Ṽ = ∫_{R/2} (A + P/ρ)`, `P = ∫_{R/2} J`, satisfies `∫ D (ρψ′)′ = 0`: integrating by parts
twice (FTC for absolutely continuous functions), `∫ Ṽ (ρψ′)′ = −∫ (ρAψ′ + Pψ′) = −∫ ρAψ′ + ∫ Jψ`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

/-- The flux `ρψ′` of a test function is a test function with no larger support. -/
theorem section7_vw_flux {R : ℝ} {ρ ψ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ioo 0 R) :
    ContDiff ℝ ∞ (fun r => ρ r * deriv ψ r) ∧ HasCompactSupport (fun r => ρ r * deriv ψ r) ∧
      tsupport (fun r => ρ r * deriv ψ r) ⊆ Ioo 0 R :=
  ⟨hρ.mul (contDiff_infty_iff_deriv.mp hψ).2, hψc.deriv.mul_left,
    tsupport_mul_subset_right.trans (tsupport_deriv_subset.trans hψs)⟩

/-- `∫ (V − Ṽ) (ρψ′)′ = 0`. -/
theorem section7_vw_ident {R : ℝ} (hR : 0 < R) {ρ V A J : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρpos : ∀ x ∈ Ioo 0 R, 0 < ρ x) (hVc : ContinuousOn V (Ioo 0 R))
    (hA : ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R, IntervalIntegrable A volume a b)
    (hJ : ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R, IntervalIntegrable J volume a b)
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 R →
      ∫ x in Ioo 0 R, V x * deriv (fun r => ρ r * deriv ψ r) x =
        ∫ x in Ioo 0 R, (J x * ψ x - ρ x * A x * deriv ψ x))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ioo 0 R) :
    ∫ x in Ioo 0 R, (V x - ∫ σ in (R / 2)..x, (A σ + (∫ t in (R / 2)..σ, J t) / ρ σ)) *
      deriv (fun r => ρ r * deriv ψ r) x = 0 := by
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
  obtain ⟨hΦ, hΦc, hΦs⟩ := section7_vw_flux (R := R) hρ hψ hψc hψs
  have hΦ' : Continuous (deriv fun r => ρ r * deriv ψ r) := hΦ.continuous_deriv (by simp)
  have hΦ's : tsupport (deriv fun r => ρ r * deriv ψ r) ⊆ Ioo 0 R := tsupport_deriv_subset.trans hΦs
  have hψ' : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hψ's : tsupport (deriv ψ) ⊆ Ioo 0 R := tsupport_deriv_subset.trans hψs
  obtain ⟨a, b, ha, hac, hcb, hb, hK⟩ := section7_vw_exists_Ioo hψc hψs hR2
  have hab : a ≤ b := by linarith
  have haR : a ∈ Ioo 0 R := ⟨ha, by linarith⟩
  have hbR : b ∈ Ioo 0 R := ⟨by linarith, hb⟩
  have hsub : uIcc a b ⊆ Ioo 0 R := ordConnected_Ioo.uIcc_subset haR hbR
  have hcm : R / 2 ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨hac.le, hcb.le⟩
  have hoff : ∀ x, x ∉ Ioo a b →
      ψ x = 0 ∧ deriv ψ x = 0 ∧ deriv (fun r => ρ r * deriv ψ r) x = 0 :=
    fun x hx => section7_vw_zero_off (fun h => hx (hK h))
  have hend : ∀ x, x ∉ Ioo a b → ρ x * deriv ψ x = 0 := fun x hx => by
    rw [(hoff x hx).2.1, mul_zero]
  -- the three set integrals over `(0,R)`
  have hi1 := section7_vw_integrableOn_mul (section7_vw_locInt_of_continuousOn hVc) hΦ'
    hΦc.deriv hΦ's
  have hi2 := section7_vw_integrableOn_mul (section7_vw_locInt_of_continuousOn hVtc) hΦ'
    hΦc.deriv hΦ's
  have hsplit : (fun x => (V x - ∫ σ in (R / 2)..x, (A σ + (∫ t in (R / 2)..σ, J t) / ρ σ)) *
      deriv (fun r => ρ r * deriv ψ r) x) = fun x => V x * deriv (fun r => ρ r * deriv ψ r) x -
        (∫ σ in (R / 2)..x, (A σ + (∫ t in (R / 2)..σ, J t) / ρ σ)) *
          deriv (fun r => ρ r * deriv ψ r) x := by
    funext x
    ring
  rw [hsplit, integral_sub hi1 hi2, hweak ψ hψ hψc hψs,
    section7_vw_setIntegral_eq ha.le hab hb.le (fun x hx => by
      rw [(hoff x hx).1, (hoff x hx).2.1]; ring),
    section7_vw_setIntegral_eq ha.le hab hb.le (fun x hx => by rw [(hoff x hx).2.2, mul_zero]),
    section7_vw_ibp (hW a haR b hbR) hcm (hΦ.of_le (by simp)) (hend a (fun h => lt_irrefl a h.1))
      (hend b (fun h => lt_irrefl b h.2))]
  -- interval integrals over `a..b`
  have hJψ : IntervalIntegrable (fun x => J x * ψ x) volume a b :=
    (hJ a haR b hbR).mul_continuousOn hψ.continuous.continuousOn
  have hAψ : IntervalIntegrable (fun x => ρ x * A x * deriv ψ x) volume a b :=
    ((hA a haR b hbR).continuousOn_mul (hρc.mono hsub)).mul_continuousOn hψ'.continuousOn
  have hPψ : IntervalIntegrable (fun x => (∫ t in (R / 2)..x, J t) * deriv ψ x) volume a b :=
    ((hPc.mono hsub).mul hψ'.continuousOn).intervalIntegrable
  have hcongr : (∫ x in a..b, (A x + (∫ t in (R / 2)..x, J t) / ρ x) * (ρ x * deriv ψ x)) =
      ∫ x in a..b, (ρ x * A x * deriv ψ x + (∫ t in (R / 2)..x, J t) * deriv ψ x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have := (hρpos x (hsub hx)).ne'
    simp only
    field_simp
  have hibp2 := section7_vw_ibp (hJ a haR b hbR) hcm (hψ.of_le (by simp))
    (hoff a (fun h => lt_irrefl a h.1)).1 (hoff b (fun h => lt_irrefl b h.2)).1
  rw [hcongr, intervalIntegral.integral_add hAψ hPψ, hibp2, intervalIntegral.integral_sub hJψ hAψ]
  ring

end PaperFormalization.Internal

end
