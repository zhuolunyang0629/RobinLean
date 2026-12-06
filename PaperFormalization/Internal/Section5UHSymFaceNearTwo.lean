module

public import PaperFormalization.Internal.Section5UHFinalSymThinStep

/-! # Face step of Lemma 5.5, symmetric clause `n = 2`: the plus phase on the quarter gap for every gap width

`section5_uh_symface_near2_statement` is the `n = 2` clause of `section5_uh_symmetric_thin_statement` (same
premises and prefix) without the thin-gap threshold `η` and the hypothesis `ε < η`. It follows from the symmetric thin step (`ε < η`) and the thick-gap plus-phase estimate
(`thick_gap_plus_phase_statement`) at `η` (`η ≤ ε`), with the larger constant. Its constant is chosen before `γ`,
so the order `β₀, β, C, γ` of the symmetric clause is kept. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Quarter-gap plus-phase estimate for all gap widths (symmetric clause `n = 2`). -/
def section5_uh_symface_near2_statement : Prop :=
  section5_reduced_decay_statement → section3_local_estimates_statement →
  section2_inclusion_holder_statement → section2_local_regularity_statement →
  thick_gap_plus_phase_statement → inclusion_neumann_c1beta_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n)
    (σ : ℝ≥0) (hσ : 0 < σ) (hσ_lt : σ < 1)
    (μ R₀ k₀ c₁ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀)
    (hk₀ : 0 < k₀) (hc₁ : 0 < c₁)
    (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_bounded : ∀ i, Bornology.IsBounded (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_domain : ∀ i, IsConnected (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_c2σ : ∀ i, ∀ x ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (B i : Set (EuclideanSpace ℝ (Fin n))) ↔ q.val y < z))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_domain : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_c11 : Geometry.has_c11_boundary Ω)
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω),
  ∀ (γ₀ : ℝ) (hγ₀ : 0 < γ₀),
  (n = 2 → ∀ (Γ : ℝ), γ₀ ≤ Γ →
    ∃ β₀ : ℝ≥0, 0 < β₀ ∧ β₀ ≤ σ ∧ ∀ β : ℝ≥0, 0 < β → β ≤ β₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ₀ ≤ γ → γ ≤ Γ →
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (c₂ : ℝ) (hc₂ : 0 < c₂)
    (hgraphs : Section3.section3_graph_geometry R₀ c₁ c₂ (fun i => (h i).val))
    (hnorms : ∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hquadratic : section5_quadratic_gap hR₀ μ hμ σ hσ hσ_lt h)
    (hcontact : closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0})
    (hfaces : ∀ i, Section3.section3Graph 0 Q 0 R₀ (fun i => (h i).val) i ⊆
      frontier (B i : Set (EuclideanSpace ℝ (Fin n))))
    (ε : ℝ) (hε : 0 < ε)
    (a : EuclideanSpace ℝ (Fin n)) (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hplacement : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) '' (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hclearance_one : ∃ ρ : ℝ, 1 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y),
  let U : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
  ∀ (hgap_chart : Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ ⊆ U)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i) (hk_lower : ∀ i, k₀ ≤ k i),
  let SΩ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
    (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  ∀ (φ : Lp ℝ 2 SΩ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : f =ᵐ[SΩ] (φ : EuclideanSpace ℝ (Fin n) → ℝ))
    (hf_c11 : ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ O ∧
      ContDiffOn ℝ 1 f O ∧ ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ f) O)
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u →
  ∀ j : Fin (n - 1),
  let refl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x =>
    a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))), (Q (x - a)).snd))
  (∀ x, x ∈ U ↔ refl x ∈ U) →
  (∀ᵐ x ∂volume.restrict U, u.val.fst.fst (refl x) = -u.val.fst.fst x) →
  (∀ᵐ x ∂volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
    u.val.snd.fst (refl x) = -u.val.snd.fst x) →
  ∃ vPlus : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiffOn ℝ 1 vPlus U ∧
    vPlus =ᵐ[volume.restrict U] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    Section3.section3HolderNorm β
      (Section3.section3GapSet U a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4)) vPlus ≤
        ENNReal.ofReal C * Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f
)

theorem section5_uh_symface_near2 (hThin : section5_uh_symmetric_thin_statement) :
    section5_uh_symface_near2_statement := by
  intro hT51 hS3 hTi hTL hN6 hH06 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded
    hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ hn' Γ hΓ
  have hT := (hThin
    hT51 hS3 hTi hTL hN6 hH06 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded
    hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀).2 hn'
  have hN := hN6 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω
    hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀
  have hT' := hT.choose_spec.2 Γ hΓ
  refine ⟨hT'.choose, hT'.choose_spec.1, hT'.choose_spec.2.1, fun β hβ hββ₀ => ?_⟩
  have hT1 := hT'.choose_spec.2.2 β hβ hββ₀
  have hN1 := hN hT.choose hT.choose_spec.1 β hβ (hββ₀.trans hT'.choose_spec.2.1)
  refine ⟨max hT1.choose hN1.choose, lt_max_of_lt_left hT1.choose_spec.1, ?_⟩
  intro γ hγ hγγ₀ hγΓ Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε a D hplacement
      hD_lipschitz hD_inside hclearance hclearance_one hgap_value U hgap_chart k hk hk_lower SΩ φ f hf hf_c11
      u hsol j refl hUrefl hodd hodd'
  by_cases hεη : ε < hT.choose
  · have H := hT1.choose_spec.2 γ hγ hγγ₀ hγΓ Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hεη
      a D hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk hk_lower φ f
      hf hf_c11 u hsol j hUrefl hodd hodd'
    exact ⟨H.choose, H.choose_spec.1, H.choose_spec.2.1, H.choose_spec.2.2.trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)⟩
  · have H := hN1.choose_spec.2 γ hγ hγγ₀ Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε
      (not_lt.1 hεη) a D hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk
      hk_lower φ f hf hf_c11 u hsol
    exact ⟨H.choose, H.choose_spec.1, H.choose_spec.2.1, H.choose_spec.2.2.trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)⟩

end PaperFormalization.Internal

end
