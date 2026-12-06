module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Internal.Section5GraphRebudget
public import PaperFormalization.Internal.Section5MainUnitArith
public import PaperFormalization.Internal.Section8StatementsTop
public import PaperFormalization.Internal.Section8UnitArith
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.Sets.Opens

/-! # Theorem 8.2 at `sup_{∂Ω}|f| = 1` from its sub-statements

`section8_general_unit_of_nodes` proves `A52.s8_general_unit_of_nodes_statement` from the statements
`s8_thin_setup_statement`, `s8_iteration_general_statement`, `s8_thick_gap_statement`, `s8_uniform_holder_statement` and `alpha_regimes_statement`. Copy of
`section5_thm_upperbound_2_unit_of_nodes` with `γ̄` in place of `γ`. The general iteration carries the critical
first-order constant `κ₂ ≤ K`; the thin setup supplies `κ₂ = C₆ (1/k₀ + 1/k₁ + |bN|)`, which is `≤ K' :=
max K (C₆ (2/k₀' + K))`, so the iteration is applied with the enlarged bound `K'` (every bound of the thin setup
is monotone in `K`, `K'` depends only on `C₆, K, k₀`). The critical clause `C |log q|` follows from
the bounded estimate since `q < 1/2` (`R₀ ≤ 1`, `ε < R₀/4`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5 PaperFormalization.Section8
  PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- Unit form of Theorem 8.2 (`_of_nodes` form). -/
theorem section8_general_unit_of_nodes : A52.s8_general_unit_of_nodes_statement := by
  intro hSETUP hITER hTHICK hL55 hREG hP51 hD27 hG811 hG836 hDLI hEVM n hn hn₃ σ hσ hσ_lt μ R₀
    k₀ c₁ hμ hR₀ hR₀_le hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11
    hΩ_lipschitz γ₀ hγ₀ g hg_lower hg_c11 γbar
  by_cases hγb : 0 < γbar
  swap
  · refine ⟨1, one_pos, ?_⟩
    intro Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces
    exact absurd (section8_unit_gbar_pos B Q (fun i => (h i).val) R₀ γ₀ g hR₀ hγ₀
      (fun i => (hgraphs.1 i).1) hfaces hg_lower) hγb
  have hθ : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hθ1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hset0 := hSETUP hP51 hD27 hG811 hG836 hDLI hEVM n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M
    hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ g hg_lower
    hg_c11 (1 / 2) hθ hθ1
  obtain ⟨β, C₆, K, hβ, -, hC₆, hK, hset⟩ := hset0
  have hthick0 := hTHICK hG836 hDLI hEVM n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B
    hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ g hg_lower
    hg_c11 (R₀ ^ 2 / 16) (by positivity)
  obtain ⟨CT, hCT, hthick⟩ := hthick0
  have h550 := hL55 hP51 hD27 hG811 hG836 hDLI hEVM n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM
    B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ g hg_lower
    hg_c11
  obtain ⟨β₅, _, _, C₅, _, h55⟩ := h550
  have hSC := hREG n hn μ γbar hμ hγb
  obtain ⟨-, -, -, -, -, hle0, hgt0, -⟩ := hSC
  have hqmax : 0 < R₀ / 4 + R₀ ^ 2 / 4 := by positivity
  -- enlarged bound `K'` (depends only on `C₆, K, k₀`)
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = max K (C₆ * (2 / k₀ + K)) := ⟨_, rfl⟩
  have hKK' : K ≤ K' := hK' ▸ le_max_left _ _
  have hK'0 : 0 ≤ K' := hK.trans hKK'
  have hit0 := hITER hP51 hD27 hG811 n hn hn₃ μ R₀ c₁ k₀ σ (1 / 2) M hμ hR₀ hσ hσ_lt hc₁ hk₀ hθ hθ1
    hM γ₀ γbar β C₆ K' hγ₀ hγb hβ hC₆ hK'0
  obtain ⟨CG, hCG, hits⟩ := hit0
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min 1 ((R₀ / 4 + R₀ ^ 2 / 4) ^
      ((min ((-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γbar))) / 2) 1 - 1) / 2)) :=
    ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmdef]; exact section5_unit_rpow_lower_pos _ _ hqmax
  have hm1 : m ≤ 1 := by rw [hmdef]; exact min_le_left _ _
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₀pos : 0 < (CG + 2 * K' + CT) / m := div_pos (by linarith only [hCG, hK'0, hCT]) hm
  have hCdef : 0 < (CG + 2 * K' + CT) / m * (1 + (Real.log 2)⁻¹) := by positivity
  have hC₀C : (CG + 2 * K' + CT) / m ≤ (CG + 2 * K' + CT) / m * (1 + (Real.log 2)⁻¹) := by
    have : 0 ≤ (CG + 2 * K' + CT) / m * (Real.log 2)⁻¹ := by positivity
    nlinarith only [this]
  have hC₀L : (CG + 2 * K' + CT) / m ≤
      (CG + 2 * K' + CT) / m * (1 + (Real.log 2)⁻¹) * Real.log 2 := by
    have h1 : (1 + (Real.log 2)⁻¹) * Real.log 2 = Real.log 2 + 1 := by field_simp
    rw [mul_assoc, h1]; nlinarith only [hC₀pos, hL2]
  refine ⟨(CG + 2 * K' + CT) / m * (1 + (Real.log 2)⁻¹), hCdef, ?_⟩
  intro Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small a D hplacement
    hD_lipschitz hD_inside hclearance hclearance_one hgap_value U hgap_chart k hk hk_lower γ
    hγ_ref hγ SΩ φ f hf hf_c11 u hsol hnorm1
  have hUo : IsOpen U := Ω.isOpen.sdiff isClosed_closure
  by_cases hthin : ε ≤ R₀ ^ 2 / 16
  · have hs := hset Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small hthin a D
      hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk
      hk_lower γ hγ_ref hγ φ f hf hf_c11 u hsol hnorm1
    obtain ⟨vPlus, hvC1, hvae, W, hb, hl, hW, w, gd, V, A, bN, bT, hloc, hbond, hVC1, hVae, hVK,
      hdec, hbT, hbN, hg0, hgH, hgL, hpkg, -⟩ := hs
    have hgeo := section5_graph_norm_rebudget (n - 1) R₀ c₁ c₂ σ M h hR₀ hM hgraphs hnorms
    have hκ2 : C₆ * (1 / k 0 + 1 / k 1 + |bN|) ≤ K' := by
      have h0 : 1 / k 0 ≤ 1 / k₀ := one_div_le_one_div_of_le hk₀ (hk_lower 0)
      have h1 : 1 / k 1 ≤ 1 / k₀ := one_div_le_one_div_of_le hk₀ (hk_lower 1)
      have h2 : (2 : ℝ) / k₀ = 1 / k₀ + 1 / k₀ := by ring
      have h3 : 1 / k 0 + 1 / k 1 + |bN| ≤ 2 / k₀ + K := by linarith only [h0, h1, h2, hbN]
      exact (mul_le_mul_of_nonneg_left h3 hC₆).trans (hK' ▸ le_max_right _ _)
    have hκ0 : 0 ≤ C₆ * (1 / k 0 + 1 / k 1 + |bN|) := by
      have := hk 0; have := hk 1; positivity
    have hit := hits ε hε hε_small hthin k hk_lower h hgeo hnorms hquadratic a Q W hb hl hW _ gd w V
      (section8_faceBonding_mono hKK' hbond) hloc hVC1 hVae (fun x hx => (hVK x hx).trans hKK') hg0
      (fun i => (hgH i).trans (ENNReal.ofReal_le_ofReal hKK'))
      (fun i t ht t' ht' => (hgL i t ht t' ht').trans
        (mul_le_mul_of_nonneg_right hKK' (norm_nonneg _)))
      _ hκ0 hκ2 hpkg
    refine ⟨vPlus, hvC1, hvae, ?_⟩
    intro x hx q Aφ α₀
    have hxf := section5_unit_gap_facts U a Q ε R₀ (fun i => (h i).val) W hW hR₀ x hx
    have hqb := section5_unit_q_bounds ε R₀ ‖(Q (x - a)).fst‖ hε hε_small (norm_nonneg _)
      hxf.2.2.2
    have hqlt := section8_unit_q_lt_half ε R₀ ‖(Q (x - a)).fst‖ hε_small (norm_nonneg _)
      hxf.2.2.2 hR₀ hR₀_le
    have he : (min α₀ 1 - 1) / 2 ≤ 0 := by have := min_le_right α₀ 1; linarith only [this]
    have hmY : m ≤ q ^ ((min α₀ 1 - 1) / 2) := by
      rw [hmdef]; exact section5_unit_rpow_lower q _ _ hqb.1 hqb.2 he
    have hgrad := section5_unit_grad_le Q a U W hUo W.isOpen vPlus V A bN K' bT hvC1 hVC1 hdec
      (hbT.trans hKK') (hbN.trans hKK') x hxf.1 hxf.2.1
    have hV := hit x hxf.2.2.1
    have hG : ‖fderiv ℝ vPlus x‖ ≤ CG * q ^ ((min α₀ 1 - 1) / 2) + 2 * K' :=
      hgrad.trans (add_le_add hV le_rfl)
    have hfin := section5_unit_absorb _ CG (2 * K') m _ (CG + 2 * K' + CT) hm hmY hm1
      hCG.le (by linarith only [hK'0]) (by linarith only [hCT]) hG
    exact section8_unit_general_clauses (2 / ((n : ℝ) * μ)) γbar α₀ _ _ q _ Aφ hnorm1 hle0 hgt0
      hqb.1 hqlt hCdef.le hC₀C hC₀L hfin
  · have hthk : R₀ ^ 2 / 16 ≤ ε := (not_le.1 hthin).le
    have hv := h55 Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small a D
      hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk
      hk_lower γ hγ_ref hγ φ f hf hf_c11 u hsol
    obtain ⟨vPlus, _, hvC1, hvae, -⟩ := hv
    have hT := hthick Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small hthk a D
      hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk
      hk_lower γ hγ_ref hγ φ f hf hf_c11 u hsol vPlus hvC1 hvae
    refine ⟨vPlus, hvC1, hvae, ?_⟩
    intro x hx q Aφ α₀
    have hxf := section5_unit_gap_facts U a Q ε R₀ (fun i => (h i).val) _ rfl hR₀ x hx
    have hqb := section5_unit_q_bounds ε R₀ ‖(Q (x - a)).fst‖ hε hε_small (norm_nonneg _)
      hxf.2.2.2
    have hqlt := section8_unit_q_lt_half ε R₀ ‖(Q (x - a)).fst‖ hε_small (norm_nonneg _)
      hxf.2.2.2 hR₀ hR₀_le
    have he : (min α₀ 1 - 1) / 2 ≤ 0 := by have := min_le_right α₀ 1; linarith only [this]
    have hmY : m ≤ q ^ ((min α₀ 1 - 1) / 2) := by
      rw [hmdef]; exact section5_unit_rpow_lower q _ _ hqb.1 hqb.2 he
    have hTx := hT x hx
    rw [hnorm1, mul_one] at hTx
    have hG : ‖fderiv ℝ vPlus x‖ ≤ 0 * q ^ ((min α₀ 1 - 1) / 2) + CT := by
      rw [zero_mul, zero_add]; exact (ENNReal.ofReal_le_ofReal_iff hCT.le).1 hTx
    have hfin := section5_unit_absorb _ 0 CT m _ (CG + 2 * K' + CT) hm hmY hm1 le_rfl
      hCT.le (by linarith only [hCG, hK'0]) hG
    exact section8_unit_general_clauses (2 / ((n : ℝ) * μ)) γbar α₀ _ _ q _ Aφ hnorm1 hle0 hgt0
      hqb.1 hqlt hCdef.le hC₀C hC₀L hfin

end PaperFormalization.Internal

end
