module

public import PaperFormalization.Internal.Section7MainStatementsBranch
public import PaperFormalization.Internal.Section7MainUnitArith

/-! # Section7MainUnit

the unit assembly of Theorem 1.2: γ < 1 by the representative statement alone; γ = 1 (critical branch for `ε < ε₀`, the baseline bound for `ε ≥ ε₀`);
γ > 1 (supercritical branch and the baseline bound); constants enlarged by `section7_unit_combine`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section7_t7_unit_of_nodes : t7_unit_of_nodes_statement := by
  intro hREP hBASE hSUP hCRIT hL7 hL56 hL55 hTi hS3 hGT hODE hODEB hCODE n hn k hk γ hγ
  have hB := hBASE hL7
  have hR := hREP hL55
  rcases lt_trichotomy γ 1 with hlt | rfl | hgt
  · refine ⟨1, 1, one_pos, one_pos, ?_⟩
    intro ε hε hε4 i₁ iₙ eₙ Ω D hΩb hΩl hDl hDi hcl hgap U SΩ φ hφ u hu xp hgr narrow α
    obtain ⟨v, h1, h2⟩ := hR n hn γ k ε u hε4 ⟨hγ, hk, hε, hΩb, hΩl, hDl, hDi, hcl, hgap, φ, hφ, hu⟩
    exact ⟨v, h1, h2, fun h => absurd h hlt.ne, fun h => absurd h (not_lt.2 hlt.le)⟩
  · obtain ⟨c, C, ε₀, hc, hC, hε₀, hcr⟩ := hCRIT hL7 hL56 hL55 hTi hS3 hGT hCODE n hn k hk
    refine ⟨c, C + |(|Real.log ε₀|)|, hc, by positivity, ?_⟩
    intro ε hε hε4 i₁ iₙ eₙ Ω D hΩb hΩl hDl hDi hcl hgap U SΩ φ hφ u hu xp hgr narrow α
    have hs : t7Sol n hn 1 k ε u := ⟨hγ, hk, hε, hΩb, hΩl, hDl, hDi, hcl, hgap, φ, hφ, hu⟩
    obtain ⟨v, h1, h2⟩ := hR n hn 1 k ε u hε4 hs
    refine ⟨v, h1, h2, fun _ => ?_, fun h => absurd h (lt_irrefl _)⟩
    have hr : 0 < c * Real.sqrt ε := mul_pos hc (Real.sqrt_pos.2 hε)
    exact section7_unit_combine (fun ε => |Real.log ε|) ε₀ C |Real.log ε₀| ε _ hC (abs_nonneg _)
      (fun h => section7_unit_log_le ε₀ ε hε₀ h (by linarith)) (fun hlt => hcr ε u hε hlt hs v h1 h2)
      (hB n hn 1 le_rfl k ε u hε hε4 hs v h1 h2 _ hr)
  · obtain ⟨c, C, ε₀, hc, hC, hε₀, hcr⟩ := hSUP hL7 hL56 hL55 hTi hS3 hGT hODE hODEB n hn γ hgt k hk
    refine ⟨c, C + |(ε₀ ^ ((t7alpha n γ - 1) / 2) + 1)|, hc, by positivity, ?_⟩
    intro ε hε hε4 i₁ iₙ eₙ Ω D hΩb hΩl hDl hDi hcl hgap U SΩ φ hφ u hu xp hgr narrow α
    have hs : t7Sol n hn γ k ε u := ⟨hγ, hk, hε, hΩb, hΩl, hDl, hDi, hcl, hgap, φ, hφ, hu⟩
    obtain ⟨v, h1, h2⟩ := hR n hn γ k ε u hε4 hs
    refine ⟨v, h1, h2, fun h => absurd h hgt.ne', fun _ => ?_⟩
    have hr : 0 < c * Real.sqrt ε := mul_pos hc (Real.sqrt_pos.2 hε)
    exact section7_unit_combine (fun ε => ε ^ ((t7alpha n γ - 1) / 2)) ε₀ C
      (ε₀ ^ ((t7alpha n γ - 1) / 2) + 1) ε _ hC
      (Real.rpow_nonneg hε.le _)
      (fun h => section7_unit_rpow_le ε₀ ε _ hε₀ h (by linarith)) (fun hlt => hcr ε u hε hlt hs v h1 h2)
      (hB n hn γ hgt.le k ε u hε hε4 hs v h1 h2 _ hr)

end PaperFormalization.Internal

end
