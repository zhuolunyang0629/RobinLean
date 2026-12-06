module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Internal.Section5UHStatementsFinal
public import PaperFormalization.Internal.Section5GraphRebudget
public import PaperFormalization.Internal.Section5MainStatements2
public import PaperFormalization.Internal.Section5MainStatements3
public import PaperFormalization.Internal.Section5MainStatements5
public import PaperFormalization.Internal.Section5MainStatements7
public import PaperFormalization.Internal.Section5MainSmallAlpha
public import PaperFormalization.Internal.Section5MainUnitArith
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.Sets.Opens

/-! # Theorem 1.1 at `sup_{∂Ω}|f| = 1` from its ingredients

`section5_thm_upperbound_unit_of_nodes` proves `thm_upperbound_unit_of_inputs_statement` from the
statements of the thin-regime setup, the symmetric iteration, the critical case and the thick-regime bound.
Thin regime `ε ≤ R₀²/16`: the setup (`θ := 1/2`), the graph re-budget
`section5_graph_norm_rebudget`, then the symmetric iteration (`μγ ≠ 1`) or the critical case (`μγ = 1`) for `V`, and
`|∇vPlus| ≤ |∇V| + 2K` on the chart. Thick regime: Lemma 5.5's `vPlus` (`γ₀ := γ`) and the thick-regime bound
(`η := R₀²/16`). The regime lemma (`section5_alpha_regimes`) selects the clause; `q ≤ R₀/4 + R₀²/4` absorbs the
constants. `C` is chosen after `γ` only. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Theorem 1.1 at `Aφ = 1` from the inputs, from the setup, the symmetric iteration, the critical case and the
thick-regime bound (`_of_nodes` form). -/
theorem section5_thm_upperbound_unit_of_nodes :
    main_thin_setup_statement → main_iteration_symmetric_statement →
    main_critical_symmetric_statement → thick_gap_gradient_statement →
    thm_upperbound_unit_of_inputs_statement := by
  intro hSETUP hITER hCRIT hTHICK hL56 hL55 hP51 hS3 hTi hGT hE1 hE2 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ
    hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ hγ
  have hθ : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hθ1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hset0 := hSETUP hL56 hL55 hTi n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded
    hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ hγ (1 / 2) hθ hθ1
  obtain ⟨β, C₆, K, hβ, -, hC₆, hK, hset⟩ := hset0
  have hthick0 := hTHICK hGT hE1 hE2 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded
    hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ hγ (R₀ ^ 2 / 16) (by positivity)
  obtain ⟨CT, hCT, hthick⟩ := hthick0
  have h550 := (hL55 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded
    hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ hγ).1 γ hγ le_rfl
  obtain ⟨β₅, _, _, C₅, _, h55⟩ := h550
  have hSC := section5_alpha_regimes n hn μ γ hμ hγ
  obtain ⟨-, -, hlt, -, hgt, -⟩ := hSC
  have hqmax : 0 < R₀ / 4 + R₀ ^ 2 / 4 := by positivity
  by_cases hcrit : μ * γ = 1
  · -- critical case `μγ = 1`: the critical case, profile `1 + κ|log q| ≥ 1`
    have hcr0 := hCRIT hP51 hS3 n hn μ R₀ c₁ k₀ σ (1 / 2) M hμ hR₀ hσ hσ_lt hc₁ hk₀ hθ hθ1 hM γ hγ
      β C₆ K hβ hC₆ hK hcrit
    obtain ⟨CC, hCC, hcr⟩ := hcr0
    refine ⟨CC + 2 * K + CT, by linarith only [hCC, hK, hCT], ?_⟩
    intro Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small a D hplacement
      hD_lipschitz hD_inside hclearance hclearance_one hgap_value U hgap_chart k hk hk_lower SΩ φ f
      hf hf_c11 u hsol hnorm1 j refl hU_symm hu_odd hum_odd _ _
    have hUo : IsOpen U := Ω.isOpen.sdiff isClosed_closure
    have hκ : 0 ≤ 1 / k 0 + 1 / k 1 := by have := hk 0; have := hk 1; positivity
    by_cases hthin : ε ≤ R₀ ^ 2 / 16
    · have hs := hset Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small hthin a D
        hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk
        hk_lower φ f hf hf_c11 u hsol hnorm1
      obtain ⟨vPlus, hvC1, hvae, W, hb, hl, hW, w, g, V, A, bN, bT, hloc, hVC1, hVae, hVK, hdec, hbT,
        hbN, hg0, hgH, hgL, hpkg, hsym⟩ := hs
      have hsj := hsym j hU_symm hu_odd hum_odd
      obtain ⟨hheven, hVodd⟩ := hsj
      have hgeo := section5_graph_norm_rebudget (n - 1) R₀ c₁ c₂ σ M h hR₀ hM hgraphs hnorms
      have hit := hcr ε hε hε_small hthin k hk_lower h hgeo hnorms hquadratic a Q W hb hl hW g w V
        hloc hVC1 hVae hVK hg0 hgH hgL hpkg j hheven hVodd
      refine ⟨vPlus, hvC1, hvae, ?_⟩
      intro x hx q Aφ α
      have hxf := section5_unit_gap_facts U a Q ε R₀ (fun i => (h i).val) W hW hR₀ x hx
      have hgrad := section5_unit_grad_le Q a U W hUo W.isOpen vPlus V A bN K bT hvC1 hVC1 hdec hbT
        hbN x hxf.1 hxf.2.1
      have hV := hit x hxf.2.2.1
      have hG : ‖fderiv ℝ vPlus x‖ ≤ CC * (1 + (1 / k 0 + 1 / k 1) * |Real.log q|) + 2 * K :=
        hgrad.trans (add_le_add hV le_rfl)
      have hY : (1 : ℝ) ≤ 1 + (1 / k 0 + 1 / k 1) * |Real.log q| := by
        have := mul_nonneg hκ (abs_nonneg (Real.log q)); linarith only [this]
      have hfin := section5_unit_absorb _ CC (2 * K) 1 _ (CC + 2 * K + CT) one_pos hY le_rfl hCC.le
        (by linarith only [hK]) (by linarith only [hCT]) hG
      rw [div_one] at hfin
      exact section5_unit11_clauses μ γ α (1 / k 0 + 1 / k 1) (CC + 2 * K + CT) q _ Aφ hnorm1 hμ hlt
        hgt (fun h' => absurd hcrit h') (fun _ => hfin)
    · have hthk : R₀ ^ 2 / 16 ≤ ε := (not_le.1 hthin).le
      have hv := h55 Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε a D hplacement
        hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk hk_lower φ f hf
        hf_c11 u hsol
      obtain ⟨vPlus, _, hvC1, hvae, -⟩ := hv
      have hT := hthick γ hγ le_rfl Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hthk a
        D hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk
        hk_lower φ f hf hf_c11 u hsol vPlus hvC1 hvae
      refine ⟨vPlus, hvC1, hvae, ?_⟩
      intro x hx q Aφ α
      have hTx := hT x hx
      rw [hnorm1, mul_one] at hTx
      have hG : ‖fderiv ℝ vPlus x‖ ≤ 0 * (1 + (1 / k 0 + 1 / k 1) * |Real.log q|) + CT := by
        rw [zero_mul, zero_add]; exact (ENNReal.ofReal_le_ofReal_iff hCT.le).1 hTx
      have hY : (1 : ℝ) ≤ 1 + (1 / k 0 + 1 / k 1) * |Real.log q| := by
        have := mul_nonneg hκ (abs_nonneg (Real.log q)); linarith only [this]
      have hfin := section5_unit_absorb _ 0 CT 1 _ (CC + 2 * K + CT) one_pos hY le_rfl le_rfl hCT.le
        (by linarith only [hCC, hK]) hG
      rw [div_one] at hfin
      exact section5_unit11_clauses μ γ α (1 / k 0 + 1 / k 1) (CC + 2 * K + CT) q _ Aφ hnorm1 hμ hlt
        hgt (fun h' => absurd hcrit h') (fun _ => hfin)
  · -- non-critical case `μγ ≠ 1`: the symmetric iteration, profile `q ^ e ≥ min 1 (qmax ^ e)`, `e ≤ 0`
    have hit0 := hITER hP51 hS3 n hn μ R₀ c₁ k₀ σ (1 / 2) M hμ hR₀ hσ hσ_lt hc₁ hk₀ hθ hθ1 hM γ hγ
      β C₆ K hβ hC₆ hK hcrit
    obtain ⟨CS, hCS, hits⟩ := hit0
    have hm := section5_unit_rpow_lower_pos (R₀ / 4 + R₀ ^ 2 / 4)
      ((min ((-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ))))
        / 2) 1 - 1) / 2) hqmax
    refine ⟨(CS + 2 * K + CT) / min 1 ((R₀ / 4 + R₀ ^ 2 / 4) ^
      ((min ((-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ))))
        / 2) 1 - 1) / 2)), div_pos (by linarith only [hCS, hK, hCT]) hm, ?_⟩
    intro Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small a D hplacement
      hD_lipschitz hD_inside hclearance hclearance_one hgap_value U hgap_chart k hk hk_lower SΩ φ f
      hf hf_c11 u hsol hnorm1 j refl hU_symm hu_odd hum_odd _ _
    have hUo : IsOpen U := Ω.isOpen.sdiff isClosed_closure
    by_cases hthin : ε ≤ R₀ ^ 2 / 16
    · have hs := hset Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small hthin a D
        hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk
        hk_lower φ f hf hf_c11 u hsol hnorm1
      obtain ⟨vPlus, hvC1, hvae, W, hb, hl, hW, w, g, V, A, bN, bT, hloc, hVC1, hVae, hVK, hdec, hbT,
        hbN, hg0, hgH, hgL, hpkg, hsym⟩ := hs
      have hsj := hsym j hU_symm hu_odd hum_odd
      obtain ⟨hheven, hVodd⟩ := hsj
      have hgeo := section5_graph_norm_rebudget (n - 1) R₀ c₁ c₂ σ M h hR₀ hM hgraphs hnorms
      have hit := hits ε hε hε_small hthin k hk_lower h hgeo hnorms hquadratic a Q W hb hl hW g w V
        hloc hVC1 hVae hVK hg0 hgH hgL hpkg j hheven hVodd
      refine ⟨vPlus, hvC1, hvae, ?_⟩
      intro x hx q Aφ α
      have hxf := section5_unit_gap_facts U a Q ε R₀ (fun i => (h i).val) W hW hR₀ x hx
      have hqb := section5_unit_q_bounds ε R₀ ‖(Q (x - a)).fst‖ hε hε_small (norm_nonneg _)
        hxf.2.2.2
      have he : (min α 1 - 1) / 2 ≤ 0 := by have := min_le_right α 1; linarith only [this]
      have hmY : min 1 ((R₀ / 4 + R₀ ^ 2 / 4) ^ ((min α 1 - 1) / 2)) ≤ q ^ ((min α 1 - 1) / 2) :=
        section5_unit_rpow_lower q _ _ hqb.1 hqb.2 he
      have hgrad := section5_unit_grad_le Q a U W hUo W.isOpen vPlus V A bN K bT hvC1 hVC1 hdec hbT
        hbN x hxf.1 hxf.2.1
      have hV := hit x hxf.2.2.1
      have hG : ‖fderiv ℝ vPlus x‖ ≤ CS * q ^ ((min α 1 - 1) / 2) + 2 * K :=
        hgrad.trans (add_le_add hV le_rfl)
      have hfin := section5_unit_absorb _ CS (2 * K) _ _ (CS + 2 * K + CT) hm hmY (min_le_left _ _)
        hCS.le (by linarith only [hK]) (by linarith only [hCT]) hG
      exact section5_unit11_clauses μ γ α (1 / k 0 + 1 / k 1) _ q _ Aφ hnorm1 hμ hlt hgt
        (fun _ => hfin) (fun h' => absurd h' hcrit)
    · have hthk : R₀ ^ 2 / 16 ≤ ε := (not_le.1 hthin).le
      have hv := h55 Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε a D hplacement
        hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk hk_lower φ f hf
        hf_c11 u hsol
      obtain ⟨vPlus, _, hvC1, hvae, -⟩ := hv
      have hT := hthick γ hγ le_rfl Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hthk a
        D hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk
        hk_lower φ f hf hf_c11 u hsol vPlus hvC1 hvae
      refine ⟨vPlus, hvC1, hvae, ?_⟩
      intro x hx q Aφ α
      have hxf := section5_unit_gap_facts U a Q ε R₀ (fun i => (h i).val) _ rfl hR₀ x hx
      have hqb := section5_unit_q_bounds ε R₀ ‖(Q (x - a)).fst‖ hε hε_small (norm_nonneg _)
        hxf.2.2.2
      have he : (min α 1 - 1) / 2 ≤ 0 := by have := min_le_right α 1; linarith only [this]
      have hmY : min 1 ((R₀ / 4 + R₀ ^ 2 / 4) ^ ((min α 1 - 1) / 2)) ≤ q ^ ((min α 1 - 1) / 2) :=
        section5_unit_rpow_lower q _ _ hqb.1 hqb.2 he
      have hTx := hT x hx
      rw [hnorm1, mul_one] at hTx
      have hG : ‖fderiv ℝ vPlus x‖ ≤ 0 * q ^ ((min α 1 - 1) / 2) + CT := by
        rw [zero_mul, zero_add]; exact (ENNReal.ofReal_le_ofReal_iff hCT.le).1 hTx
      have hfin := section5_unit_absorb _ 0 CT _ _ (CS + 2 * K + CT) hm hmY (min_le_left _ _) le_rfl
        hCT.le (by linarith only [hCS, hK]) hG
      exact section5_unit11_clauses μ γ α (1 / k 0 + 1 / k 1) _ q _ Aφ hnorm1 hμ hlt hgt
        (fun _ => hfin) (fun h' => absurd h' hcrit)

end PaperFormalization.Internal

end
