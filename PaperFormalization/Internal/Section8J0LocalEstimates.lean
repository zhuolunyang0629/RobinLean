module

public import PaperFormalization.Internal.Section8StatementsLocal
public import PaperFormalization.Internal.Section3LocalEstimatesRoot
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Section 8: the variable Theorem 3.1 from the first estimate and the mean control

`section8_local_estimates_of_nodes` proves `s8_local_estimates_of_nodes_statement`: the variable first estimate
and the variable mean control, taken as hypotheses, give the variable local estimates (the variable Theorem 3.1).
Pattern: `section3_local_estimates_of_dong27_of_mean_control`. Constants: `C₁` from the first estimate and
`C₂ = C₁ (1 + C (1 + |Λ|))` with `C` from the mean control. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3 PaperFormalization.Internal.A52

/-- The variable Theorem 3.1 from the first estimate and the mean control. -/
theorem section8_local_estimates_of_nodes : s8_local_estimates_of_nodes_statement := by
  intro hE1 hMC hDong n hn β hβ_pos hβ_lt γ₀ Λ R c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨C₁, hC₁, hE⟩ := hE1 hDong n hn β hβ_pos hβ_lt γ₀ Λ R c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨C, hC, hM⟩ := hMC n hn β hβ_pos hβ_lt γ₀ Λ R c₁ c₂ hγ₀ hR hc₁ hc₂
  have hK : 0 ≤ C * (1 + |Λ|) := by positivity
  refine ⟨C₁, C₁ * (1 + C * (1 + |Λ|)), hC₁, by positivity, ?_⟩
  intro ε hε hεR a Q h hg
  obtain ⟨W, hW, hb, hl⟩ := section3_gap_domain_exists n hn R c₁ c₂ ε hR hc₁ hε a Q h hg
  refine ⟨W, hW, hb, hl, ?_⟩
  intro Γ g u hΓ hgH hrobin x₀ hx₀
  dsimp only
  intro hlegal
  obtain ⟨v, hv, hvae, hsup, hL⟩ :=
    hE ε hε hεR a Q h hg W hb hl hW Γ g u hΓ hgH hrobin x₀ hx₀ hlegal
  have hmean := hM ε hε hεR a Q h hg W hb hl hW Γ g u hΓ hgH hrobin x₀ hx₀ hlegal v hv hvae hsup
  have hle : ENNReal.ofReal (C * (1 + Λ)) ≤ ENNReal.ofReal (C * (1 + |Λ|)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith [le_abs_self Λ]) hC.le)
  have hmean' := hmean.trans (mul_le_mul' hle le_rfl)
  obtain ⟨hmeas, hpos, hfin, hsub⟩ := section3_local_estimates_root_patch_facts hb hε hg hW hx₀
  have hmem : MemLp (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) 2
      (volume.restrict (section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
        (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst))) :=
    (Lp.memLp u.val.fst).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hshift := section3_averageL2_shift n _ _
    (section3Mean (section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
      (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst)) u.val.fst)
    (((Γ 1 0 + ε / 2) * g 0 0 + (Γ 0 0 + ε / 2) * g 1 0) / (ε + Γ 0 0 + Γ 1 0)) hmeas hpos hfin hmem
  exact ⟨v, hv, hvae, hL, section3_local_estimates_root_combine hC₁.le hK hL hshift hmean'⟩

end PaperFormalization.Internal

end
