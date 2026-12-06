module

public import PaperFormalization.Internal.Section5UHFinalSymFaceStep
public import PaperFormalization.Internal.Section5UHFinalSymThinStep
public import PaperFormalization.Internal.Section5UHSymFaceNearTwo
public import PaperFormalization.Internal.Section5UHSymFaceConst
public import PaperFormalization.Internal.Section5UHFaceTLocal
public import PaperFormalization.Internal.Section5UHFaceTranslate
public import PaperFormalization.Internal.Section5UHFaceGlueMain
public import PaperFormalization.Internal.Section5UHBridgeC11Datum
public import Mathlib.Tactic.Linarith

/-! # Lemma 5.5, symmetric clause `n = 2`: the face step from the symmetric thin step

`section5_uh_symface_two_statement` is the `n = 2` clause of `section5_uh_symmetric_face_statement` (same premises
and prefix).
Route (the proof of the general clause, with the symmetric quantifier order): the quarter-gap estimate for every gap width
(`section5_uh_symface_near2`; its constant `Cn` is chosen before `γ`), the exterior representative from the local regularity estimate
(`section5_uh_face_tlocal`; its constant `CT` depends on `γ₀` and `β` only), uniform charts `(ρ, L)` of `∂Bᵢ`
(`section5_uh_face_charts_config`), and the one-sided extension (`section5_uh_face_glue`). The face constant
`1 + max (2·CT·(1+L)·ρ^(1-β) + Cn·(1+L)^β) (2/ρ^β)` is therefore chosen before `γ`. The symmetry hypotheses are only
passed to the thin step. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The face step, symmetric clause `n = 2`. -/
def section5_uh_symface_two_statement : Prop :=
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
  ∃ w : EuclideanSpace ℝ (Fin n) → ℝ,
    (∀ i, ContinuousOn w (U ∪ frontier (D i : Set (EuclideanSpace ℝ (Fin n))))) ∧
    w =ᵐ[volume.restrict U] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    ∀ i, Section3.section3HolderNorm β (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) w ≤
      ENNReal.ofReal C * Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f
)

theorem section5_uh_symface_two (hThin : section5_uh_symmetric_thin_statement) :
    section5_uh_symface_two_statement := by
  intro hT51 hS3 hTi hTL hN6 hH06 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded
    hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ hn' Γ hΓ
  have hN := section5_uh_symface_near2 hThin
    hT51 hS3 hTi hTL hN6 hH06 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded
    hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ hn' Γ hΓ
  have hch := section5_uh_face_charts_config σ (fun i => (B i : Set (EuclideanSpace ℝ (Fin n))))
    hB_bounded hB_c2σ
  refine ⟨hN.choose, hN.choose_spec.1, hN.choose_spec.2.1, fun β hβ hββ₀ => ?_⟩
  have hβσ : β ≤ σ := hββ₀.trans hN.choose_spec.2.1
  have hβ1 : β ≤ 1 := hβσ.trans hσ_lt.le
  have hNβ := hN.choose_spec.2.2 β hβ hββ₀
  have hT := section5_uh_face_tlocal hTL n hn σ β hβ hβσ hσ_lt γ₀ k₀ R₀ hγ₀ hk₀ hR₀ B
    hB_bounded hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz
  refine ⟨_, section5_uh_symface_const_pos (L := hch.choose_spec.2.choose) (CT := hT.choose)
    (Cn := hNβ.choose) β hch.choose_spec.1, ?_⟩
  intro γ hγ hγγ₀ hγΓ Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε a D hplacement
      hD_lipschitz hD_inside hclearance hclearance_one hgap_value U hgap_chart k hk hk_lower SΩ φ f hf hf_c11
      u hsol j refl hUrefl hodd hodd'
  have HT := hT.choose_spec.2 Q (fun i => (h i).val) c₁ c₂ hc₁ hc₂ hgraphs hcontact hfaces ε hε a D
    hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value γ hγ hγγ₀ k hk hk_lower φ f hf
    hf_c11 u hsol
  have HN := hNβ.choose_spec.2 γ hγ hγγ₀ hγΓ Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε a D
    hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk hk_lower φ f hf
    hf_c11 u hsol j hUrefl hodd hodd'
  have hfin := (section5_c11_datum_boundary_norm n β hβ1 Ω hΩ_bounded f hf_c11).2
  exact section5_uh_face_glue (D := fun i => (D i : Set (EuclideanSpace ℝ (Fin n))))
    (G4 := Section3.section3GapSet U a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4))
    (G8 := Section3.section3GapSet ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 8))
    Ω.isOpen (fun i => (D i).isOpen) hD_inside hclearance_one.choose_spec.1 hclearance_one.choose_spec.2
    hε hgap_value hch.choose_spec.1 hch.choose_spec.2.choose_spec.1
    (hch.choose_spec.2.choose_spec.2 a (fun i => (if i = 0 then ε / 2 else -ε / 2) •
      Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))
      (fun i => (D i : Set (EuclideanSpace ℝ (Fin n)))) hplacement) hβ hβ1
    ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hfin.ne).symm hT.choose_spec.1.le hNβ.choose_spec.1.le
    (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.trans (by linarith)⟩)
    (fun x hx => hx.1) HT.choose_spec.1 HT.choose_spec.2.1 HT.choose_spec.2.2.1 HT.choose_spec.2.2.2
    HN.choose_spec.1.continuousOn HN.choose_spec.2.1 HN.choose_spec.2.2

end PaperFormalization.Internal

end
