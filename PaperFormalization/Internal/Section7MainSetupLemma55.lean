module

public import PaperFormalization.Internal.Section7MainSetupLemma55Aux
public import PaperFormalization.Internal.Section5UHFinalInclusionRep
public import PaperFormalization.Internal.Section5UHBridgePlacement

/-! # Theorem 1.2, setup core: the Lemma 5.5 part

`section7_t7_setupA_l55 : t7_setupA_l55_statement`. Lemma 5.5 (general clause, `γ₀ := γ`) at a fixed frame and
graphs of the unit-configuration geometry (`σ = 1/2`, `R₀ = 1/2`, `μ = 1`), `Aφ ≤ 5`, `L = 5 (C₅.₅/k₀ + C₅.₅/k₁)`; the inclusion
representative given by the Section 2 inclusion Hölder estimate equals `vMinus` on each (open) `Dᵢ`, so the `C¹` and `fderiv` bounds transfer
(as in `section5_main_thin_setup_of_nodes`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section7_t7_setupA_l55 : t7_setupA_l55_statement := by
  intro hL55 hTi hgeo n hn γ hγ hγ1 k hk
  obtain ⟨hQex, hΩb, hΩd, hΩc, hΩl, hBb, hBd, hct, hε_geo, hfin⟩ := hgeo n hn
  have hfin := hfin (1 / 2 : ℝ≥0) (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hB_c2σ, ⟨h, hh⟩, hex⟩ := hfin
  obtain ⟨Q, hQ⟩ := hQex
  obtain ⟨M, c₁, c₂, hc₁, hc₂, hM0, hgraphs, hnorms, hquad, hfaces, -, hεpart⟩ := hex Q h hQ hh
  have hk₀ : 0 < min (k 0) (k 1) := lt_min (hk 0) (hk 1)
  have h55 := (hL55 n hn (1 / 2) (by norm_num) (by norm_num) 1 (1 / 2) (min (k 0) (k 1)) c₁
    one_pos (by norm_num) hk₀ hc₁ M hM0 (t7B n hn) hBb hBd hB_c2σ (t7Ω n) hΩb hΩd hΩc hΩl γ hγ).1 γ hγ le_rfl
  obtain ⟨β, hβ0, hβσ, C, hC, hC55⟩ := h55
  have hrep := section5_uh_final_inclusion_rep hTi n hn (1 / 2) (1 / 2) (by norm_num) le_rfl (by norm_num) γ hγ
    (t7B n hn) hBd hB_c2σ (t7Ω n) hΩb hΩd hΩc hΩl
  obtain ⟨CI, hCI, hCI'⟩ := hrep
  refine ⟨β, 5 * (C / k 0 + C / k 1), hβ0, ?_, ?_, ?_⟩
  · have : (β : ℝ) ≤ 1 / 2 := by exact_mod_cast hβσ
    linarith
  · have h0 := div_nonneg hC.le (hk 0).le
    have h1 := div_nonneg hC.le (hk 1).le
    positivity
  intro ε u hε1 hsol
  obtain ⟨hγ', hk', hε, hΩb', hΩl', hDl, hDi, hcl, hgv, φ, hφ, hrob⟩ := hsol
  obtain ⟨hDl', hDc, hDsub, ⟨ρ, hρ, hclr1⟩, hgapv⟩ := hε_geo ε hε hε1
  obtain ⟨hplace, hchart⟩ := hεpart ε hε hε1
  have hf := hφ.symm
  have hfc := section7_l55_coord_c11 n (t7i1 n hn)
  have h55c := hC55 Q h c₂ hc₂ hgraphs hnorms hquad hct hfaces ε hε 0 (t7D n hn ε) hplace hDl hDi hcl
    ⟨ρ, hρ, hclr1⟩ hgv hchart k hk (fun i => by fin_cases i <;> simp) φ _ hf hfc u hrob
  obtain ⟨vPlus, vMinus, -, -, hvMinae, hvMinC1, -, hDmin⟩ := h55c
  have hrepc := hCI' (1 / 2) Q (fun i => (h i).val) hfaces ε hε 0 (t7D n hn ε) hplace hDl hDi hcl hgv γ hγ le_rfl
    k hk φ _ hf hfc u hrob
  obtain ⟨vM, hvMae, hvMcont, -, -⟩ := hrepc
  have hDsub' : ∀ i, (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (t7D n hn ε 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ t7D n hn ε 1 := fun i => by
    fin_cases i
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  have hvMeq : ∀ i, Set.EqOn vM vMinus (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) := fun i =>
    section5_setup_eqOn_of_ae (t7D n hn ε i).isOpen (hDsub' i) hvMae hvMinae
      ((hvMcont i).mono subset_closure) (hvMinC1 i).continuousOn
  refine ⟨vM, hvMcont, hvMae, fun i => (hvMinC1 i).congr fun x hx => hvMeq i hx, fun i => ?_⟩
  refine section7_l55_transfer (t7D n hn ε i).isOpen (hvMeq i) β ((hDmin i).trans ?_)
  have hx := section7_setupA_supNorm_x1_le n hn
  refine (mul_le_mul' le_rfl hx).trans ?_
  rw [← ENNReal.ofReal_mul (div_nonneg hC.le (hk i).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 := div_nonneg hC.le (hk 0).le
  have h1 := div_nonneg hC.le (hk 1).le
  fin_cases i <;> simp <;> nlinarith

end PaperFormalization.Internal

end
