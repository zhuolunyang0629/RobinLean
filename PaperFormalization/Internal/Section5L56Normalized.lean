module

public import PaperFormalization.Internal.Section5L56Statements
public import PaperFormalization.Internal.Section5L56Statements2
public import PaperFormalization.Internal.Section5L56Statements4

/-! # Lemma 5.6: normalized from physical

Proof of `section5_l56_normalized_of_physical_statement`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section5_l56_normalized_of_physical : section5_l56_normalized_of_physical_statement := by
  intro H n hn σ hσ hσ_lt R₀ k₀ c₁ hR₀ hk₀ hc₁ M hM B hB_b hB_d hB_c Ω hΩ_b hΩ_d hΩ_c hΩ_l γ hγ
  have H1 := H n hn σ hσ hσ_lt 1 R₀ k₀ c₁ zero_lt_one hR₀ hk₀ hc₁ M hM B hB_b
    hB_d hB_c Ω hΩ_b hΩ_d hΩ_c hΩ_l γ hγ
  obtain ⟨β, hβ, hβσ, H2⟩ := H1
  refine ⟨β, hβ, hβσ, fun Aφ hA => ?_⟩
  have H2' := H2 Aφ hA
  obtain ⟨C, hC, H3⟩ := H2'
  refine ⟨C, hC, ?_⟩
  intro Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε a D hplacement hD_l hD_in hcl
    hcl1 hgap U hgap_chart k hk hk_lower SΩ φ f hf hf_c11 u hrobin hsup Vminus phase um Tminus
  have H4 := H3 Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε a D
    hplacement hD_l hD_in hcl hcl1 hgap hgap_chart k hk hk_lower φ f hf hf_c11 u hrobin hsup
  obtain ⟨g, hg, hA, hB, hC'⟩ := H4
  refine ⟨g, hg, hA, hB, ?_⟩
  intro coeff A bTang bNormal gNew
  obtain ⟨W, hb, hl, hW, w, hw1, hw2, hC2⟩ := hC'
  refine ⟨W, hb, hl, hW, w, hw1, hw2, ?_⟩
  intro δ X vFlat
  obtain ⟨Y, hY, DV, m1, m2, m3, hC3⟩ := hC2
  refine ⟨Y, hY, DV, m1, m2, m3, ?_⟩
  intro ball
  obtain ⟨vbar, hC4⟩ := hC3
  refine ⟨vbar, ?_⟩
  intro v d p c e s T tr
  obtain ⟨F, G₁, G₂, Gt₁, Gt₂, f1, f2, f3, f4, f5, f6, hae⟩ := hC4
  refine ⟨F, G₁, G₂, Gt₁, Gt₂, f1, f2, f3, f4, f5, f6, ?_⟩
  filter_upwards [hae] with t ht
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16⟩ := ht
  have he : e t = (h 0).val t - (h 1).val t - 1 * ‖t‖ ^ 2 := by simp only [e, one_mul]
  exact ⟨i1, i2, i3, i4, i5, i6, by rw [he]; exact i7, i8, i9,
    fun h' => i10 (by rw [one_mul]; exact h'), fun h' => i11 (by rw [one_mul]; exact h'), i12,
    by rw [he]; exact i13, i14, fun h' => i15 (by rw [one_mul]; exact h'),
    fun h' => i16 (by rw [one_mul]; exact h')⟩

end PaperFormalization.Internal

end
