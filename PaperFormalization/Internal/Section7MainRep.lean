module

public import PaperFormalization.Internal.Section7MainStatementsGeo
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Theorem 1.2: the `C¹` representative (Section7MainRep)

`section7_t7_rep_of_geometry`: the geometry of the unit configuration and Lemma 5.5's general clause (`γ₀ := γ`, `σ = R₀ = 1/2`, `μ = 1`,
`a = 0`, datum `f = x₁`, which is `C^{1,1}`) give the `C¹` representative of `u₊` on `U`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section7_rep_x1_c11 (n : ℕ) (hn : 2 ≤ n) :
    ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) => x (t7i1 n hn)) Set.univ ∧
    ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => x (t7i1 n hn))) Set.univ := by
  have hL : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) => x (t7i1 n hn)) :=
    ((EuclideanSpace.proj (t7i1 n hn) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).contDiff
  refine ⟨hL.contDiffOn, 0, ?_⟩
  have : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => x (t7i1 n hn)) =
      fun _ => (EuclideanSpace.proj (t7i1 n hn) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
    funext x
    exact ((EuclideanSpace.proj (t7i1 n hn) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).fderiv
  rw [this]
  exact LipschitzWith.const _ |>.lipschitzOnWith

theorem section7_t7_rep_of_geometry : t7_rep_of_geometry_statement := by
  intro hGeo hIF n hn γ k ε u hε4 hsol
  obtain ⟨hQ, hb, hc, hc11, hlip, hBb, hBc, hcont, hE, hS⟩ := hGeo n hn
  obtain ⟨hγ, hk, hε, hΩb, hΩl, hDl, hDi, hcl, hgv, φ, hφ, hrob⟩ := hsol
  have hσ : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hσ1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  obtain ⟨hB2, hgex, hrest⟩ := hS (1 / 2) hσ hσ1 (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨M, c₁, c₂, hc₁, hc₂, hM, hgg, hnorm, hquad, hfaces, -, hrest2⟩ :=
    hrest hQ.choose hgex.choose hQ.choose_spec hgex.choose_spec
  obtain ⟨hplace, hgapsub⟩ := hrest2 ε hε hε4
  obtain ⟨-, -, -, ⟨ρ, hρ, hcl1⟩, -⟩ := hE ε hε hε4
  have hk₀ : 0 < min (k 0) (k 1) := lt_min (hk 0) (hk 1)
  have hklow : ∀ i, min (k 0) (k 1) ≤ k i := by
    intro i; fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  obtain ⟨hf1, hf2⟩ := section7_rep_x1_c11 n hn
  have hIF' := (hIF n hn (1 / 2) hσ hσ1 1 (1 / 2) (min (k 0) (k 1)) c₁ one_pos (by norm_num) hk₀ hc₁
    M hM (t7B n hn) hBb hBc hB2 (t7Ω n) hb hc hc11 hlip γ hγ).1 γ hγ le_rfl
  obtain ⟨β, hβ, hβσ, C, hC, hmain⟩ := hIF'
  obtain ⟨vP, vM, h1, h2, -⟩ := hmain hQ.choose hgex.choose c₂ hc₂ hgg hnorm hquad hcont hfaces ε hε 0
    (t7D n hn ε) hplace hDl hDi ⟨ρ, lt_trans zero_lt_one hρ, hcl1⟩ ⟨ρ, hρ, hcl1⟩ hgv hgapsub k hk hklow φ
    (fun x => x (t7i1 n hn)) hφ.symm ⟨Set.univ, isOpen_univ, Set.subset_univ _, hf1, hf2⟩ u hrob
  exact ⟨vP, h1, h2⟩
end PaperFormalization.Internal

end
