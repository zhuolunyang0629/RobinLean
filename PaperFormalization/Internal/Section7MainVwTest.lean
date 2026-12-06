module

public import PaperFormalization.Internal.Section7MainVwIbp
public import PaperFormalization.Internal.Section4FibrePrimitiveTests

/-! # Theorem 1.2, the very weak integrated equation: the weighted test space (Section7MainVwTest)

The very weak integrated equation. For `ρ > 0` on `(0,R)` the derivatives `ρψ′` of test functions `ψ` supported in
`(0,R)` are exactly the test functions `χ` with `∫ χ/ρ = 0`: here, `χ − (∫ χ/ρ) ρ b = ρψ′` for a fixed bump `b`
with `∫ b = 1`. Consequently, if `∫ D (ρψ′)′ = 0` for all `ψ`, then `∫ D χ′ = (∫ χ/ρ) ∫ D (ρb)′`; and
`∫ G χ′ = −∫ χ/ρ` for `G = ∫_{R/2} 1/ρ`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

/-- `χ − (∫ χ/ρ) ρ b = ρ ψ′` for a test function `ψ` supported in `(0,R)`. -/
theorem section7_vw_test_primitive {R : ℝ} {ρ χ b : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρpos : ∀ x ∈ Ioo 0 R, 0 < ρ x)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ Ioo 0 R)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (hbs : tsupport b ⊆ Ioo 0 R)
    (hb1 : ∫ x, b x = 1) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo 0 R ∧
      (fun r => ρ r * deriv ψ r) = fun r => χ r - (∫ x, χ x / ρ x) * (ρ r * b r) := by
  set m := ∫ x, χ x / ρ x with hm
  have hq : ContDiff ℝ ∞ (fun x => χ x / ρ x) :=
    section7_vw_contDiff_div hχ hρ (fun x hx => (hρpos x (hχs hx)).ne')
  have hqs : tsupport (fun x => χ x / ρ x) ⊆ tsupport χ := by
    apply closure_mono
    intro x hx
    exact Function.mem_support.2 (fun h0 => (Function.mem_support.1 hx) (by simp [h0]))
  have hqc : HasCompactSupport (fun x => χ x / ρ x) :=
    hχc.of_isClosed_subset (isClosed_tsupport _) hqs
  have hgsub : tsupport (fun x => χ x / ρ x - m * b x) ⊆ tsupport χ ∪ tsupport b := by
    refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
    by_contra hn
    simp only [mem_union, not_or] at hn
    exact (Function.mem_support.1 hx) (by
      rw [image_eq_zero_of_notMem_tsupport hn.1, image_eq_zero_of_notMem_tsupport hn.2]
      simp)
  have hgc : HasCompactSupport (fun x => χ x / ρ x - m * b x) :=
    (hχc.union hbc).of_isClosed_subset (isClosed_tsupport _) hgsub
  let gT : TestFunction ⟨Ioo 0 R, isOpen_Ioo⟩ ℝ ⊤ :=
    ⟨fun x => χ x / ρ x - m * b x, hq.sub (contDiff_const.mul hb), hgc,
      hgsub.trans (union_subset hχs hbs)⟩
  have hg0 : (∫ x, gT x) = 0 := by
    change (∫ x, (χ x / ρ x - m * b x)) = 0
    rw [integral_sub (hq.continuous.integrable_of_hasCompactSupport hqc)
      ((hb.continuous.integrable_of_hasCompactSupport hbc).const_mul m), integral_const_mul, hb1,
      mul_one, ← hm, sub_self]
  obtain ⟨Φ, hΦ⟩ := exists_interval_test_primitive gT hg0
  have hd : ∀ x, deriv Φ x = χ x / ρ x - m * b x := fun x =>
    (testFunction_lineDeriv_one Φ x).symm.trans (hΦ x)
  refine ⟨Φ, Φ.contDiff, Φ.hasCompactSupport, Φ.tsupport_subset, ?_⟩
  funext r
  rw [hd r]
  by_cases hr : r ∈ Ioo 0 R
  · have := (hρpos r hr).ne'
    field_simp
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hr (hχs h)),
      image_eq_zero_of_notMem_tsupport (fun h => hr (hbs h))]
    simp

/-- `∫ D χ′ = (∫ χ/ρ) ∫ D (ρb)′` when `∫ D (ρψ′)′ = 0` for every test function `ψ`. -/
theorem section7_vw_test_pair {R : ℝ} {ρ D χ b : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρpos : ∀ x ∈ Ioo 0 R, 0 < ρ x) (hDc : ContinuousOn D (Ioo 0 R))
    (hD : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 R →
      ∫ x in Ioo 0 R, D x * deriv (fun r => ρ r * deriv ψ r) x = 0)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ Ioo 0 R)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (hbs : tsupport b ⊆ Ioo 0 R)
    (hb1 : ∫ x, b x = 1) :
    (∫ x in Ioo 0 R, D x * deriv χ x) =
      (∫ x, χ x / ρ x) * ∫ x in Ioo 0 R, D x * deriv (fun r => ρ r * b r) x := by
  obtain ⟨ψ, hψ, hψc, hψs, hψe⟩ := section7_vw_test_primitive hρ hρpos hχ hχc hχs hb hbc hbs hb1
  set m := ∫ x, χ x / ρ x
  have hθ : ContDiff ℝ ∞ (fun r => ρ r * b r) := hρ.mul hb
  have hθc : HasCompactSupport (fun r => ρ r * b r) := hbc.mul_left
  have hθs : tsupport (fun r => ρ r * b r) ⊆ Ioo 0 R := tsupport_mul_subset_right.trans hbs
  have h0 := hD ψ hψ hψc hψs
  rw [hψe] at h0
  have hder : ∀ x, deriv (fun r => χ r - m * (ρ r * b r)) x =
      deriv χ x - m * deriv (fun r => ρ r * b r) x := fun x =>
    ((hχ.differentiable (by simp) x).hasDerivAt.sub
      ((hθ.differentiable (by simp) x).hasDerivAt.const_mul m)).deriv
  have hDl := section7_vw_locInt_of_continuousOn hDc
  have hi1 : IntegrableOn (fun x => D x * deriv χ x) (Ioo 0 R) :=
    section7_vw_integrableOn_mul hDl (hχ.continuous_deriv (by simp)) hχc.deriv
      ((tsupport_deriv_subset).trans hχs)
  have hi2 : IntegrableOn (fun x => D x * deriv (fun r => ρ r * b r) x) (Ioo 0 R) :=
    section7_vw_integrableOn_mul hDl (hθ.continuous_deriv (by simp)) hθc.deriv
      ((tsupport_deriv_subset).trans hθs)
  have h1 : (fun x => D x * deriv (fun r => χ r - m * (ρ r * b r)) x) =
      fun x => D x * deriv χ x - m * (D x * deriv (fun r => ρ r * b r) x) := by
    funext x
    rw [hder x]
    ring
  rw [h1, integral_sub hi1 (hi2.const_mul m), integral_const_mul] at h0
  linarith

/-- `∫ G χ′ = −∫ χ/ρ` for `G = ∫_{R/2} 1/ρ`. -/
theorem section7_vw_test_G {R : ℝ} (hR : 0 < R) {ρ χ : ℝ → ℝ} (hρc : ContinuousOn ρ (Ioo 0 R))
    (hρpos : ∀ x ∈ Ioo 0 R, 0 < ρ x)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ Ioo 0 R) :
    (∫ x in Ioo 0 R, (∫ σ in (R / 2)..x, (ρ σ)⁻¹) * deriv χ x) = -∫ x, χ x / ρ x := by
  have hR2 : R / 2 ∈ Ioo 0 R := ⟨by linarith, by linarith⟩
  obtain ⟨a, b, ha, hac, hcb, hb, hK⟩ := section7_vw_exists_Ioo hχc hχs hR2
  have hab : a ≤ b := by linarith
  have hoff : ∀ x, x ∉ Ioo a b → χ x = 0 ∧ deriv χ x = 0 := fun x hx =>
    let h := section7_vw_zero_off (ρ := ρ) (fun h => hx (hK h))
    ⟨h.1, h.2.1⟩
  have hρi : ContinuousOn (fun σ => (ρ σ)⁻¹) (Ioo 0 R) :=
    hρc.inv₀ (fun x hx => (hρpos x hx).ne')
  have hint : IntervalIntegrable (fun σ => (ρ σ)⁻¹) volume a b :=
    section7_vw_locInt_of_continuousOn hρi a ⟨ha, by linarith⟩ b ⟨by linarith, hb⟩
  rw [section7_vw_setIntegral_eq ha.le hab hb.le (fun x hx => by rw [(hoff x hx).2, mul_zero]),
    section7_vw_integral_eq hab (fun x hx => by rw [(hoff x hx).1, zero_div]),
    section7_vw_ibp hint (by rw [uIcc_of_le hab]; exact ⟨hac.le, hcb.le⟩) (hχ.of_le (by simp))
      (hoff a (fun h => lt_irrefl a h.1)).1 (hoff b (fun h => lt_irrefl b h.2)).1]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp only
  rw [inv_mul_eq_div]

end PaperFormalization.Internal

end
