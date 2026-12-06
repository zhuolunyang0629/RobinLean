module

public import PaperFormalization.Internal.Section8L55MinusStatement
public import PaperFormalization.Internal.Section2InclusionNeumannOfInputs
public import PaperFormalization.Internal.Section5UHFinalInclusionRep
public import PaperFormalization.Internal.Section5UHFinalThinAux
public import PaperFormalization.Internal.Section5UHBridgeBoundary
public import PaperFormalization.Internal.Section5UHBridgeC11Datum
public import PaperFormalization.Internal.Section5UHBridgePlacement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases

/-! # The variable Lemma 5.5: the minus phase from the inclusion Hölder estimate, the inclusion gradient estimate, the `L∞` bound, the face bonding

`section8_l55_minus_of_nodes : section8_l55_minus_of_nodes_statement`. Copy of
`section5_uh_final_minus_phase` (which uses the Section 2 inclusion Hölder estimate, the inclusion gradient estimate and the inclusion Neumann `C^{1,β}` estimate), with the inclusion Hölder estimate replaced by the variable one (fixed exponent `β_T`, lowered to
`β ≤ β_T` on the bounded `Dᵢ ⊆ Ω` by `section5_uh_final_seminorm_lower`; the `|vM| ≤ Aφ` bound from the `L∞` bound) and the inclusion gradient estimate by its variable version
(with the face bonding's bounds/Lipschitz on `γ|∂Dᵢ`), the inclusion Neumann `C^{1,β}` estimate from GT 8.36 (`inclusion_neumann_c1beta_of_inputs`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

theorem section8_l55_minus_of_nodes : section8_l55_minus_of_nodes_statement := by
  intro hTINS hG3V hLINF hBOND h51 hD27 hGT811 hG836 hDL hEM n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM
    B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ g hg_lower hg_c11 γbar
  have hNeu := inclusion_neumann_c1beta_of_inputs hG836
  obtain ⟨βT, hβT, hβT1, CT, hCT, hT⟩ := hTINS hDL hEM n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B
    hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ g hg_lower hg_c11
  obtain ⟨Λ, -, hbond⟩ := hBOND n hn σ hσ hσ_lt R₀ c₁ hR₀ hc₁ M hM B hB_bounded γ₀ hγ₀ g hg_lower hg_c11
  have hDmex : ∃ Dm : ℝ, 1 ≤ Dm ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - y‖ ≤ Dm := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hΩ_bounded
    refine ⟨max 1 C, le_max_left _ _, fun x hx y hy => ?_⟩
    rw [← dist_eq_norm]
    exact (hC hx hy).trans (le_max_right _ _)
  obtain ⟨Dm, hDm1, hDm⟩ := hDmex
  refine ⟨min βT σ, lt_min hβT hσ, min_le_right _ _, fun β hβ hββ₀ => ?_⟩
  have hββT : β ≤ βT := hββ₀.trans (min_le_left _ _)
  have hβ1 : β < 1 := lt_of_le_of_lt hββT hβT1
  obtain ⟨CG, hCG, hG3⟩ := hG3V hNeu n hn σ β hβ hβ1 γ₀ Λ k₀ hγ₀ hk₀ B hB_bounded hB_c2σ
  have hCI : 0 < Dm * CT := mul_pos (by linarith only [hDm1]) hCT
  refine ⟨CG * (Dm * CT + 1), mul_pos hCG (by linarith only [hCI]), ?_⟩
  intro Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small a D hplacement hD_lipschitz
    hD_inside hclearance hclearance_one hgap_value U hgap_chart k hk hk_lower γ hγ_ref hγ SΩ φ f hf hf_c11 u
    hsol CF w hCF hwc hwae hwH
  obtain ⟨-, -, hγb, hγc, hγlip⟩ := hbond Q h c₂ hc₂ hgraphs hnorms hfaces ε hε a D hplacement γ hγ_ref
  obtain ⟨vM, hvMae, hvM⟩ := hT Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small a D
    hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk hk_lower γ hγ_ref hγ
    φ f hf hf_c11 u hsol
  have hD_domain := (section5_placement_transport n R₀ ε a Q (fun i => (h i).val) B D hB_domain hfaces
    hplacement).1
  have hAφ_lt := (section5_c11_datum_boundary_norm n β hβ1.le Ω hΩ_bounded f hf_c11).2
  have hAex : ∃ A : ℝ, A = (section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f).toReal :=
    ⟨_, rfl⟩
  obtain ⟨A, hA⟩ := hAex
  have hA0 : 0 ≤ A := hA ▸ ENNReal.toReal_nonneg
  have hAφ_eq : section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f = ENNReal.ofReal A := by
    rw [hA, ENNReal.ofReal_toReal hAφ_lt.ne]
  have hess : eLpNorm φ ∞ SΩ ≤ ENNReal.ofReal A := (section5_ess_sup_le_sup n Ω φ f hf).trans hAφ_eq.le
  have hlinf0 := hLINF n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance ⟨ε, hε, hgap_value⟩
    hΩ_domain hD_domain γ hγ k hk φ u hγc hsol
  dsimp only at hlinf0
  have hlinf := hlinf0.2
  have hvM_abs : ∀ i, ∀ x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))), |vM x| ≤ A := by
    intro i
    have hDV : (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1 := by
      intro x hx
      fin_cases i
      · exact Or.inl hx
      · exact Or.inr hx
    exact section5_uh_final_abs_le_of_eLpNorm (D i).isOpen (((hvM i).1).mono subset_closure)
      (ae_restrict_of_ae_restrict_of_subset hDV hvMae) hA0
      ((eLpNorm_mono_measure _ (Measure.restrict_mono hDV le_rfl)).trans (hlinf.trans hess))
  have hvMsemi0 : ∀ i, section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n))) vM ≤
      ENNReal.ofReal (Dm * (CT / k i * A)) := by
    intro i
    refine section5_uh_final_seminorm_lower hββT hβT1.le (mul_nonneg (div_nonneg hCT.le (hk i).le) hA0)
      hDm1 (fun x hx y hy => hDm x (hD_inside i hx) y (hD_inside i hy)) ?_
    refine (hvM i).2.trans ((mul_le_mul_of_nonneg_left hess zero_le).trans ?_)
    rw [← ENNReal.ofReal_mul (div_nonneg hCT.le (hk i).le)]
  -- amplitude for the inclusion gradient estimate
  have hKex : ∃ K : ℝ, K = (CF + Dm * CT + 1) * A := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := hKex
  have hKe : K = CF * A + Dm * CT * A + A := by rw [hK]; ring
  have hFA := mul_nonneg hCF hA0
  have hIA := mul_nonneg hCI.le hA0
  have hK0 : 0 ≤ K := by linarith only [hKe, hFA, hIA, hA0]
  have hAK : A ≤ K := by linarith only [hKe, hFA, hIA]
  have hwK : ∀ i, section3HolderNorm β (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) w ≤
      ENNReal.ofReal K := by
    intro i
    refine (hwH i).trans ?_
    rw [hAφ_eq, ← ENNReal.ofReal_mul hCF]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hKe, hIA, hA0])
  have hvMsup : ∀ i, section3SupNorm (D i : Set (EuclideanSpace ℝ (Fin n))) vM ≤ ENNReal.ofReal K := by
    intro i
    unfold section3SupNorm
    refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs]
    exact (hvM_abs i x x.2).trans hAK
  have hvMsemi : ∀ i, section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n))) vM ≤
      ENNReal.ofReal (K / k i) := by
    intro i
    refine (hvMsemi0 i).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show Dm * (CT / k i * A) = Dm * CT * A / k i by ring]
    exact div_le_div_of_nonneg_right (by linarith only [hKe, hFA, hA0]) (hk i).le
  have hDc : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => x + (a + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))) ''
          (B i : Set (EuclideanSpace ℝ (Fin n))) := by
    intro i
    rw [hplacement i]
    congr 1
    funext x
    abel
  have hG3' := hG3 Ω D
    (fun i => a + (if i = 0 then ε / 2 else -ε / 2) •
      Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))
    hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u
    hγb hγlip hk_lower hDc hsol K w vM hK0 hwc hwae hwK (fun i => (hvM i).1) hvMae hvMsup hvMsemi
  obtain ⟨vMinus, h1, h2, h3⟩ := hG3'
  refine ⟨vMinus, h1, h2, ?_⟩
  intro i
  refine (h3 i).trans ?_
  have hki := hk i
  rw [hAφ_eq, ← ENNReal.ofReal_mul
    (div_nonneg (mul_nonneg (mul_nonneg hCG.le (by linarith only [hCI])) (by linarith only [hCF])) hki.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show CG * (Dm * CT + 1) * (CF + 1) / k i * A = CG * ((Dm * CT + 1) * (CF + 1) * A / k i) by ring]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hki.le) hCG.le
  have he : (Dm * CT + 1) * (CF + 1) * A = CF * A + Dm * CT * A + A + CF * (Dm * CT) * A := by ring
  have hFIA := mul_nonneg (mul_nonneg hCF hCI.le) hA0
  linarith only [hKe, he, hFIA]

end PaperFormalization.Internal

end
