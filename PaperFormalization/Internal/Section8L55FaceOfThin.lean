module

public import PaperFormalization.Internal.Section8L55FaceNear
public import PaperFormalization.Internal.Section8L55FaceTLocal
public import PaperFormalization.Internal.Section5UHFaceTranslate
public import PaperFormalization.Internal.Section5UHFaceGlueMain
public import PaperFormalization.Internal.Section5UHBridgeC11Datum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # The variable Lemma 5.5 face step from the thin step

`section8_l55_face_of_thin : section8_l55_face_of_thin_statement`. Copy of the Section 5 `section5_uh_face_of_thin`:
the quarter-gap estimate for every gap width (`section8_l55_near_of_thin`: thin step for `ε < η`, the thick plus-phase otherwise), the
exterior representative of the local regularity estimate (`section8_l55_face_tlocal`, with the face bonding's bounds, Lipschitz constant and continuity
of `γ|∂Dᵢ`), uniform charts of `∂Bᵢ` (`section5_uh_face_charts_config`, γ-free) and the one-sided extension
(`section5_uh_face_glue`, γ-free). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5 PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

theorem section8_l55_face_of_thin : section8_l55_face_of_thin_statement := by
  intro hThin hN6V hTLV hLINF hBOND h51 hD27 hGT811 hG836 hDL hEM n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁
    M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ g hg_lower hg_c11 γbar
  obtain ⟨β₀, hβ₀, hβ₀σ, hNear⟩ := section8_l55_near_of_thin hThin hN6V hBOND h51 hD27 hGT811 hG836 hDL hEM
    n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11
    hΩ_lipschitz γ₀ hγ₀ g hg_lower hg_c11
  obtain ⟨Λ, -, hbond⟩ := hBOND n hn σ hσ hσ_lt R₀ c₁ hR₀ hc₁ M hM B hB_bounded γ₀ hγ₀ g hg_lower hg_c11
  refine ⟨β₀, hβ₀, hβ₀σ, fun β hβ hββ₀ => ?_⟩
  have hβσ : β ≤ σ := hββ₀.trans hβ₀σ
  have hβ1 : β ≤ 1 := hβσ.trans hσ_lt.le
  obtain ⟨Cn, hCn, hNear'⟩ := hNear β hβ hββ₀
  obtain ⟨CT, hCT, hTL'⟩ := section8_l55_face_tlocal hTLV hLINF hG836 hDL hEM n hn σ β hβ hβσ hσ_lt γ₀ Λ k₀ R₀
    hγ₀ hk₀ hR₀ B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz
  obtain ⟨ρ, hρ, L, hL, hcharts⟩ := section5_uh_face_charts_config σ (fun i => (B i : Set (EuclideanSpace ℝ (Fin n))))
    hB_bounded hB_c2σ
  have hρβ : 0 < ρ ^ (β : ℝ) := Real.rpow_pos_of_pos hρ _
  have hCpos : 0 < 1 + max (2 * CT * (1 + L) * ρ ^ (1 - (β : ℝ)) + Cn * (1 + L) ^ (β : ℝ))
      (2 / ρ ^ (β : ℝ)) := by
    have h2 : 0 < 2 / ρ ^ (β : ℝ) := div_pos two_pos hρβ
    have h3 := le_max_right (2 * CT * (1 + L) * ρ ^ (1 - (β : ℝ)) + Cn * (1 + L) ^ (β : ℝ))
      (2 / ρ ^ (β : ℝ))
    linarith
  refine ⟨_, hCpos, ?_⟩
  intro Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small a D hplacement hD_lipschitz
    hD_inside hclearance hclearance_one hgap_value U hgap_chart k hk hk_lower γ hγ_ref hγ SΩ φ f hf hf_c11 u hsol
  obtain ⟨-, -, hγb, hγc, hγlip⟩ := hbond Q h c₂ hc₂ hgraphs hnorms hfaces ε hε a D hplacement γ hγ_ref
  have HT := hTL' Q (fun i => (h i).val) c₁ c₂ hc₁ hc₂ hgraphs hcontact hfaces ε hε a D hplacement
    hD_lipschitz hD_inside hclearance hclearance_one hgap_value γ hγ hγb hγlip hγc k hk hk_lower φ f hf hf_c11
    u hsol
  have HN := hNear' Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small a D hplacement
    hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk hk_lower γ hγ_ref hγ φ f hf
    hf_c11 u hsol
  have hfin := (section5_c11_datum_boundary_norm n β hβ1 Ω hΩ_bounded f hf_c11).2
  exact section5_uh_face_glue (D := fun i => (D i : Set (EuclideanSpace ℝ (Fin n))))
    (G4 := Section3.section3GapSet U a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4))
    (G8 := Section3.section3GapSet ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 8)) Ω.isOpen
    (fun i => (D i).isOpen) hD_inside hclearance_one.choose_spec.1 hclearance_one.choose_spec.2 hε
    hgap_value hρ hL (hcharts a (fun i => (if i = 0 then ε / 2 else -ε / 2) •
      Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))
      (fun i => (D i : Set (EuclideanSpace ℝ (Fin n)))) hplacement) hβ hβ1
    ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hfin.ne).symm hCT.le hCn.le
    (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.trans (by linarith)⟩)
    (fun x hx => hx.1) HT.choose_spec.1 HT.choose_spec.2.1 HT.choose_spec.2.2.1 HT.choose_spec.2.2.2
    HN.choose_spec.1.continuousOn HN.choose_spec.2.1 HN.choose_spec.2.2

end PaperFormalization.Internal

end
