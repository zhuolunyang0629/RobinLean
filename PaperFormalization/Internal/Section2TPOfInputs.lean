module

public import PaperFormalization.Internal.Section2TPStatement
public import PaperFormalization.Internal.Section2LocalRegularityOfInputs
public import PaperFormalization.Internal.Section2LocalRegularityOfInputsStatement
public import PaperFormalization.Internal.Section2InclusionHolderOfInputs
public import PaperFormalization.Internal.Section2SepHolderPoint
public import PaperFormalization.Internal.Section2SepRegularityAux
public import PaperFormalization.Internal.Section2NormBoundary
public import PaperFormalization.Internal.Section2LinfBound
public import PaperFormalization.Internal.Section5UHBridgeBoundary
public import PaperFormalization.Internal.Section2TPAux
public import PaperFormalization.Internal.Section2TPOuter
public import PaperFormalization.Internal.Section2TPPlus
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Preliminary regularity: `section2_preliminary_regularity_of_inputs`

The printed preliminary regularity statement, conditional on exactly the GT 8.36, Dong–Li 2.6
and Evans–Morrey statements. Inputs: the local regularity statement (`section2_local_regularity_of_inputs` with `ρ₀ = 1`,
`δ = 1/4`; the gap patch `R₀/8` is inside `R₀/2`), the inclusion Hölder estimate
(`section2_preliminary_inclusion_holder_of_inputs`, identity rotations), the outer Dirichlet estimate (`gt836_outer_dirichlet`
at the radius `r = min(rΩ, 1/4)`, so its cylinder misses `closure D`), the interior estimate, and the L∞ bound with `section5_ess_sup_le_sup` for the `L∞`
clauses, together with the boundary norm. Constant: `max(C_in, (3 + 2/(s₁/4)^β) max(C_TL, 2C₁₁, C₁₂))`,
`s₁ = r/(8(MΩ+1))`; no diameter or chart count. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

open GT836V12 (gt836_variable_statement)

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)

/-- The printed preliminary regularity statement (`section2_preliminary_regularity_statement`, the
`Section2.preliminary_regularity` type) from the GT 8.36, Dong–Li and Evans–Morrey statements. -/
theorem section2_preliminary_regularity_of_inputs :
    section2_preliminary_regularity_of_inputs_statement := by
  intro hGT hE1 hE2 n hn β hβ0 hβ1 γ₀ hγ₀ R₀ hR₀ B hBb hBc hBβ rΩ MΩ hrΩ hMΩ
  have hTL := section2_local_regularity_of_inputs hGT hE1 hE2 n hn β hβ0 hβ1 γ₀ hγ₀ R₀ hR₀ B
    hBb hBc hBβ 1 (1 / 4) one_pos (by norm_num) (by norm_num)
  have hIN := section2_preliminary_inclusion_holder_of_inputs hE1 hE2 n hn β hβ0 hβ1 γ₀ hγ₀ B hBβ
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min rΩ (1 / 4) := ⟨_, rfl⟩
  have hr : 0 < r := hrdef ▸ lt_min hrΩ (by norm_num)
  have hr4 : r ≤ 1 / 4 := hrdef ▸ min_le_right _ _
  have hrr : r ≤ rΩ := hrdef ▸ min_le_left _ _
  have h11 := section2_tp_v11 hGT n hn β hβ0 hβ1 r MΩ hr hMΩ
  have h12 := section2_sep_holder_v12 hGT n hn β hβ0 hβ1 (r / (8 * (MΩ + 1)) / 4) (by positivity)
  obtain ⟨CTL, hCTL, hTL'⟩ := hTL
  obtain ⟨CIN, hCIN, hIN'⟩ := hIN
  obtain ⟨C₁₁, hC₁₁, hV⟩ := h11
  obtain ⟨C₁₂, hC₁₂, hI⟩ := h12
  refine ⟨max CIN ((3 + 2 / (r / (8 * (MΩ + 1)) / 4) ^ (β : ℝ)) * max CTL (max (2 * C₁₁) C₁₂)),
    lt_max_of_lt_left hCIN, ?_⟩
  intro Q h c₁ c₂ hc₁ hc₂ hgraphs hcontact hfaces ε hε a D hpl Ω hΩb hΩL hDL hDin hclear hΩc
    hDc hgapv hΩch hcl1 γ hγ hγ₀γ k hk φ f hf hfβ u hsol U V S F
  have hΩβ := section2_character_boundary n β rΩ MΩ Ω hΩch
  have hch := section2_sep_reg_character_mono hΩch hr hrr le_rfl
  obtain ⟨ρ, hρ1, hρ⟩ := hcl1
  have hlinf := section2_linf_bound_of_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear
    ⟨ε, hε, hgapv⟩ hΩc hDc γ hγ k hk φ u hsol
  have hB4 := section5_ess_sup_le_sup n Ω φ f hf
  have hin := hIN' (fun _ => LinearIsometryEquiv.refl ℝ (𝔼 n))
    (fun j => a + (if j = 0 then ε / 2 else -ε / 2) •
      Q.symm (WithLp.toLp 2 ((0 : 𝔼 (n - 1)), (1 : ℝ))))
    D (section2_tp_placement B D a _ ε hpl) Ω hΩb hΩL hDL hDin hclear hΩc hDc ⟨ε, hε, hgapv⟩
    hΩβ γ hγ hγ₀γ k hk φ f hf hfβ u hsol
  obtain ⟨vM, hvMae, hvMb⟩ := hin
  have htl := hTL' Q h c₁ c₂ hc₁ hc₂ hgraphs hcontact hfaces ε hε a D hpl Ω hΩb hΩL hDL hDin
    hclear hΩc hDc hgapv hΩβ (fun x hx y hy => hρ1.le.trans (hρ x hx y hy)) γ hγ hγ₀γ k hk φ f
    hf hfβ u hsol
  obtain ⟨v, hv, hvC, hvae, hvb⟩ := htl
  have hk0 := hk 0
  have hk1 := hk 1
  have hκ : 1 ≤ 1 + 1 / k 0 + 1 / k 1 := by
    have := one_div_pos.2 hk0
    have := one_div_pos.2 hk1
    linarith
  refine ⟨⟨hlinf.1.trans hB4, hlinf.2.trans hB4⟩, vM, v, hv, hvMae,
    fun i => ⟨(hvMb i).1, (hvMb i).2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_max_left _ _) (hk i).le)) hB4)⟩, hvC, hvae, ?_⟩
  have hplus := section2_tp_plus hsol hΩc hDc β hβ0 r MΩ C₁₁ C₁₂ CTL (1 + 1 / k 0 + 1 / k 1)
    hr hr4 hMΩ hC₁₁.le hC₁₂.le hCTL hκ hV hI hch ρ hρ1 hρ f hf hfβ
    (Section3.section3GapSet U a Q ε R₀ h 0 (R₀ / 2))
    ({x ∈ U | Metric.infDist x ((D 0 : Set (𝔼 n)) ∪ D 1) < 1 / 4} \
      Section3.section3GapSet U a Q ε R₀ h 0 (R₀ / 8))
    (fun y hy hy4 => ⟨⟨hy.1, hy4⟩,
      fun hg => hy.2 (section2_tp_gap_mono _ _ _ _ _ _ _ (by linarith) hg)⟩)
    v hv hvC hvae (fun x hx => hv x hx.1.1) hvb
  refine hplus.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

end PaperFormalization.Internal

end
