module

public import PaperFormalization.Internal.Section5MainStatements3
public import PaperFormalization.Internal.Section5ThickGeom
public import PaperFormalization.Internal.Section5ThickPatch
public import PaperFormalization.Internal.Section2SepRegularity
public import PaperFormalization.Internal.Section2SepRegularityStatement
public import PaperFormalization.Internal.Section2SepHolderPoint
public import PaperFormalization.Internal.Section2SepHolderTransfer
public import PaperFormalization.Internal.Section2LocalRegularityOfInputsAux
public import PaperFormalization.Internal.Section5UHStatementsA3B
public import PaperFormalization.Internal.Section5UHBridgeBoundary
public import PaperFormalization.Internal.Section5UHBridgeC11Datum
public import PaperFormalization.Internal.Section5UHBridgePlacement
public import PaperFormalization.Internal.Section5UHVerticalAffineLip
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! # The gradient bound in the thick regime `ε ≥ η`

`section5_thick_gap_gradient : thick_gap_gradient_statement` (the radius of the separated local regularity
estimate and the case threshold are both `r_S = min(η, 1)/8`). For a gap point `x` over `‖t‖ < R₀/2`:
(a) if `x` is `r_S`-close to `D₀ ∪ D₁`, it is `r_S`-close to a frontier point `x₀` of some `Dᵢ`;
`B(x₀, 4r_S) ⊆ Ω` misses `closure D_l` (`4r_S ≤ 1/2 < ρ`, `4r_S < η ≤ ε`) and the separated local regularity estimate at radius `r_S`
(its premises from the bridge lemmas) bounds `|∇v(x)|` by `C_S(1 + 1/kᵢ)‖φ‖∞ ≤ C_S(1 + 1/k₀)‖φ‖∞`;
(b) otherwise both face points over `x` are `r_S`-far, so `B(x, ρ₁) ⊆ gapSet(univ, R₀) ⊆ U`
(`ρ₁ = min(R₀/2, r_S/(2(1 + M₀ + M₁)))`, faces `Mᵢ`-Lipschitz) and the interior `C¹,β` estimate (GT 8.36) at radius `ρ₁/2` bounds
`|∇v(x)|` by `C_V‖φ‖∞`. Finally `‖φ‖∞ ≤ sup_{∂Ω}|f|` (the Section 2 `L∞` bound). Conditional on GT 8.36, the Dong–Li Theorem 2.6 identity and the Evans–Morrey estimate. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)

/-- The thick-regime gradient bound: for `ε ≥ η`, every `C¹` representative of `u₊` on `U` has
`|∇v| ≤ C · sup_{∂Ω} |f|` on the gap over `‖t‖ < R₀/2`, `C` chosen before `γ ≥ γ₀`, the placement and
the solution. Conditional on GT 8.36, the Dong–Li Theorem 2.6 identity and the Evans–Morrey estimate. -/
theorem section5_thick_gap_gradient : thick_gap_gradient_statement := by
  intro hGT hE1 hE2 n hn σ _hσ _hσ_lt _μ R₀ k₀ _c₁ _hμ hR₀ hk₀ _hc₁ M hM B hB_bounded hB_domain
    hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ η hη
  have hβ0 : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hβ1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hrSex : ∃ r : ℝ, r = min η 1 / 8 := ⟨_, rfl⟩
  obtain ⟨rS, hrSdef⟩ := hrSex
  have hrS : 0 < rS := by rw [hrSdef]; positivity
  have hrS1 : 4 * rS ≤ 1 := by rw [hrSdef]; linarith [min_le_right η 1]
  have hrSη : 4 * rS < η := by
    have h1 : 0 < min η 1 := by positivity
    rw [hrSdef]
    linarith [min_le_left η 1]
  have hB_c1β : ∀ i, section2_has_c1beta_boundary (1 / 2 : ℝ≥0) (B i) := fun i =>
    section5_c2sigma_chart_c1beta_boundary n σ (1 / 2) hβ1.le (B i) (hB_c2σ i)
  have hSEP := section2_separated_local_regularity hGT hE1 hE2 n hn (1 / 2) hβ0 hβ1 γ₀ hγ₀ B
    hB_bounded hB_domain hB_c1β rS hrS
  obtain ⟨CS, hCS, hS⟩ := hSEP
  have hM0 := hM 0
  have hM1 := hM 1
  have hρ₁ex : ∃ r : ℝ, r = min (R₀ / 2) (rS / (2 * (1 + M 0 + M 1))) := ⟨_, rfl⟩
  obtain ⟨ρ₁, hρ₁def⟩ := hρ₁ex
  have hρ₁ : 0 < ρ₁ := by rw [hρ₁def]; positivity
  have hρ₁R : ρ₁ ≤ R₀ / 2 := by rw [hρ₁def]; exact min_le_left _ _
  have hρ₁r : ρ₁ ≤ rS / (2 * (1 + M 0 + M 1)) := by rw [hρ₁def]; exact min_le_right _ _
  have hρ₁q : ρ₁ * (2 * (1 + M 0 + M 1)) ≤ rS := (le_div_iff₀ (by positivity)).1 hρ₁r
  have hρ₁0 : (1 + M 0) * ρ₁ ≤ rS := by
    nlinarith [mul_nonneg hρ₁.le hM0, mul_nonneg hρ₁.le hM1]
  have hρ₁1 : (1 + M 1) * ρ₁ ≤ rS := by
    nlinarith [mul_nonneg hρ₁.le hM0, mul_nonneg hρ₁.le hM1]
  have hV12 := section2_sep_holder_v12 hGT n hn (1 / 2) hβ0 hβ1 (ρ₁ / 2) (by positivity)
  obtain ⟨CV, hCV, hV⟩ := hV12
  refine ⟨CS * (1 + 1 / k₀) + CV, by positivity, ?_⟩
  intro γ hγ hγ_lower Q h _c₂ _hc₂ _hgraphs hnorms _hquadratic _hcontact hfaces ε hε hthick a D
    hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value U hgap_chart k hk
    hk_lower SΩ φ f hf hf_c11 u hsol v hvC hvae x hx
  have hUo : IsOpen U := Ω.isOpen.sdiff isClosed_closure
  have hxU : x ∈ U := hx.1
  have hB4 := section5_ess_sup_le_sup n Ω φ f hf
  have hB3 := section5_c11_datum_boundary_norm n (1 / 2) hβ1.le Ω hΩ_bounded f hf_c11
  have hfin : eLpNorm φ ∞ SΩ ≠ ⊤ := (hB4.trans_lt hB3.2).ne
  have hB5 := section5_placement_transport n R₀ ε a Q (fun i => (h i).val) B D hB_domain hfaces
    hplacement
  have hΩc1β := section5_c11_c1beta_boundary n (1 / 2) hβ1.le Ω hΩ_c11
  have hΦ0 : 0 ≤ (eLpNorm φ ∞ SΩ).toReal := ENNReal.toReal_nonneg
  have hC0 : 0 ≤ CS * (1 + 1 / k₀) + CV := by positivity
  have hbound : ‖fderiv ℝ v x‖ ≤ (CS * (1 + 1 / k₀) + CV) * (eLpNorm φ ∞ SΩ).toReal := by
    by_cases hnear : ∃ p ∈ (D 0 : Set (𝔼 n)) ∪ D 1, dist x p < rS
    · obtain ⟨p, hp, hxp⟩ := hnear
      have hi : ∃ i : Fin 2, p ∈ (D i : Set (𝔼 n)) := by
        rcases hp with hp | hp
        · exact ⟨0, hp⟩
        · exact ⟨1, hp⟩
      obtain ⟨i, hpi⟩ := hi
      have hxi : x ∉ closure (D i : Set (𝔼 n)) := fun hc =>
        hxU.2 (closure_mono (section5_thick_subset_union (fun l => (D l : Set (𝔼 n))) i) hc)
      have hx₀ := section5_thick_frontier_near (D i : Set (𝔼 n)) x p rS hxi hpi hxp
      obtain ⟨x₀, hx₀f, hxx₀⟩ := hx₀
      obtain ⟨ρ', hρ', hcl'⟩ := hclearance_one
      have hgeom := section5_thick_near_geom (Ω : Set (𝔼 n)) Ω.isOpen
        (fun l => (D l : Set (𝔼 n))) hD_inside ρ' hρ' hcl' ε hgap_value rS hrS hrS1
        (by linarith) i x₀ hx₀f
      have hpl : ∀ l, (D l : Set (𝔼 n)) = (fun y => y + (a + (if l = 0 then ε / 2 else -ε / 2) •
          Q.symm (WithLp.toLp 2 ((0 : 𝔼 (n - 1)), (1 : ℝ))))) '' (B l : Set (𝔼 n)) := by
        intro l
        rw [hplacement l]
        congr 1
        funext y
        abel
      have hSx := hS (fun l => a + (if l = 0 then ε / 2 else -ε / 2) •
          Q.symm (WithLp.toLp 2 ((0 : 𝔼 (n - 1)), (1 : ℝ)))) D hpl Ω hΩ_bounded hΩ_lipschitz
        hD_lipschitz hD_inside hclearance hΩ_domain hB5.1 ⟨ε, hε, hgap_value⟩ hΩc1β γ hγ
        hγ_lower k hk φ f hf hB3.1 u hsol i x₀ hx₀f hgeom.1 hgeom.2
      have hki := hk i
      have hd := section5_thick_deriv_of_patch (1 / 2) U (U ∩ Metric.ball x₀ rS)
        (hUo.inter Metric.isOpen_ball) Set.inter_subset_left _ v hvC hvae (CS * (1 + 1 / k i))
        (by positivity) _ hfin hSx x ⟨hxU, Metric.mem_ball.2 hxx₀⟩
      have hkk : 1 / k i ≤ 1 / k₀ := one_div_le_one_div_of_le hk₀ (hk_lower i)
      have hc : CS * (1 + 1 / k i) ≤ CS * (1 + 1 / k₀) + CV := by
        have := mul_le_mul_of_nonneg_left (add_le_add_left hkk 1) hCS.le
        linarith
      exact hd.trans (mul_le_mul_of_nonneg_right hc hΦ0)
    · have hfar : ∀ p ∈ (D 0 : Set (𝔼 n)) ∪ D 1, rS ≤ dist p x := fun p hp => by
        rw [dist_comm]
        exact not_lt.1 fun h' => hnear ⟨p, hp, h'⟩
      have hfarc := section2_tl_closure_dist hfar
      have hfaces' : ∀ i, section3Graph a Q ε R₀ (fun i => (h i).val) i ⊆
          closure ((D 0 : Set (𝔼 n)) ∪ D 1) := fun i =>
        (hB5.2.1 i).trans (frontier_subset_closure.trans
          (closure_mono (section5_thick_subset_union (fun l => (D l : Set (𝔼 n))) i)))
      have hlip : ∀ i, ∀ s ∈ Metric.ball (0 : 𝔼 (n - 1)) R₀,
          ∀ t ∈ Metric.ball (0 : 𝔼 (n - 1)) R₀, ‖(h i).val s - (h i).val t‖ ≤ M i * ‖s - t‖ :=
        fun i s hs t ht => by
          have hb := section5_c2_bounds (h i) (hM i) (hnorms i)
          exact (section5_c2_lipschitz (h i) hb.2.1 hb.2.2 s hs t ht).1
      have hball := section5_thick_far_geom a Q ε R₀ (fun i => (h i).val) M hM hlip _ hfaces' U
        rS ρ₁ hρ₁ hρ₁R hρ₁0 hρ₁1 x hx hfarc
      have hballU : Metric.ball x (2 * (ρ₁ / 2)) ⊆ U := by
        rw [mul_div_cancel₀ ρ₁ two_ne_zero]
        exact hball.trans hgap_chart
      have hd := section5_thick_far_bound hsol hΩ_domain hB5.1 (1 / 2) (ρ₁ / 2) CV
        (by positivity) hCV hV hfin v hvC hvae x hballU
      have hc : CV ≤ CS * (1 + 1 / k₀) + CV := by
        have : 0 ≤ CS * (1 + 1 / k₀) := by positivity
        linarith
      exact hd.trans (mul_le_mul_of_nonneg_right hc hΦ0)
  calc ENNReal.ofReal ‖fderiv ℝ v x‖
      ≤ ENNReal.ofReal ((CS * (1 + 1 / k₀) + CV) * (eLpNorm φ ∞ SΩ).toReal) :=
        ENNReal.ofReal_le_ofReal hbound
    _ = ENNReal.ofReal (CS * (1 + 1 / k₀) + CV) * eLpNorm φ ∞ SΩ :=
        (section2_sep_holder_ofReal_mul_toReal hC0 hfin).symm
    _ ≤ ENNReal.ofReal (CS * (1 + 1 / k₀) + CV) *
          section3SupNorm (frontier (Ω : Set (𝔼 n))) f :=
        mul_le_mul' le_rfl hB4

end PaperFormalization.Internal

end
