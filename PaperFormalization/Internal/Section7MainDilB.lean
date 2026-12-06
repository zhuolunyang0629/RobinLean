module

public import PaperFormalization.Internal.Section7MainDilBCore
public import PaperFormalization.Internal.Section7MainStatementsUnit

/-! # Section7MainDilB

The dilation step of Theorem 1.2: `section7_t7_dilation_of_transport : t7_dilation_of_transport_statement`
(Theorem 1.2 for general `μ > 0` from the dilation transport of the Robin problem and the unit-form statement
`main_thm_unit_statement` at `γ′ = μγ`, `ε′ = με`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open PaperFormalization.Section3

namespace PaperFormalization.Internal

/-- The unit-form statement `main_thm_unit_statement` in the abbreviation form (with the packed solution predicate `t7Sol`). -/
theorem section7_dilB_unit_form (hU7 : main_thm_unit_statement) (n : ℕ) (hn : 2 ≤ n)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i) (γ : ℝ) (hγ : 0 < γ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      ∀ u' : ↥(Sobolev.piecewise_h1_subspace (t7Ω n) (t7D n hn ε 0) (t7D n hn ε 1)),
      t7Sol n hn γ k ε u' →
      ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 v (t7U n hn ε) ∧
        v =ᵐ[volume.restrict (t7U n hn ε)] (u'.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
        (γ = 1 → ENNReal.ofReal (1 / C * |Real.log ε|) ≤
          section3SupNorm (t7narrow n hn ε (c * Real.sqrt ε)) (fderiv ℝ v)) ∧
        (1 < γ → ENNReal.ofReal (1 / C * ε ^ ((t7alpha n γ - 1) / 2)) ≤
          section3SupNorm (t7narrow n hn ε (c * Real.sqrt ε)) (fderiv ℝ v)) := by
  obtain ⟨c, C, hc, hC, h⟩ := hU7 n hn k hk γ hγ
  refine ⟨c, C, hc, hC, fun ε hε hε4 u' hsol => ?_⟩
  obtain ⟨hγ', hk', hε', hΩb, hΩl, hDl, hDi, hcl, hgap, φ, hφ, hu⟩ := hsol
  exact h ε hε hε4 hΩb hΩl hDl hDi hcl hgap φ hφ u' hu

/-- Theorem 1.2 from the dilation transport of the Robin problem and the unit-form statement, by the dilation `x ↦ μx`. -/
theorem section7_t7_dilation_of_transport : t7_dilation_of_transport_statement := by
  intro hDIL hU7 n hn μ hμ k hk γ hγ
  have hU := section7_dilB_unit_form hU7 n hn k hk (μ * γ) (mul_pos hμ hγ)
  have hM : 0 < max (1 + |Real.log μ| / Real.log 4) (μ ^ (-((t7alpha n (μ * γ) - 1) / 2))) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hμ _) (le_max_right _ _)
  refine ⟨hU.choose / Real.sqrt μ, hU.choose_spec.choose *
      max (1 + |Real.log μ| / Real.log 4) (μ ^ (-((t7alpha n (μ * γ) - 1) / 2))),
    div_pos hU.choose_spec.choose_spec.1 (Real.sqrt_pos.2 hμ),
    mul_pos hU.choose_spec.choose_spec.2.1 hM, ?_⟩
  intro ε hε hεlt i₁ iₙ eₙ Ω D hΩb hΩl hDl hDi hcl hgap U SΩ φ hφ u hu xp hgr narrow α
  have hε4 : μ * ε < 1 / 4 := by
    rw [lt_div_iff₀ (by positivity)] at hεlt; linarith
  have hA := hDIL n hn μ hμ k hk γ hγ ε hε hεlt hΩb hΩl hDl hDi hcl hgap φ hφ u hu
  have hB := hU.choose_spec.choose_spec.2.2 (μ * ε) (mul_pos hμ hε) hε4 hA.choose
    hA.choose_spec.1
  exact section7_dilB_core n hn μ γ ε hU.choose hU.choose_spec.choose hμ hε hε4
    hU.choose_spec.choose_spec.2.1 u.val.fst.fst hA.choose.val.fst.fst hB.choose hA.choose_spec.2
    hB.choose_spec.1 hB.choose_spec.2.1 hB.choose_spec.2.2.1 hB.choose_spec.2.2.2

end PaperFormalization.Internal

end
