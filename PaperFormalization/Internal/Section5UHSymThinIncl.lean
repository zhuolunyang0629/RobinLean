module

public import PaperFormalization.Internal.Section5UHStatementsFinalInside
public import PaperFormalization.Internal.Section5UHStatementsA3B
public import PaperFormalization.Internal.Section5UHSymThinAux
public import PaperFormalization.Internal.Section5UHBridgeBoundary
public import PaperFormalization.Internal.Section5UHBridgeC11Datum
public import PaperFormalization.Internal.Section5UHBridgePlacement
public import PaperFormalization.Internal.Section2LinfBound
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Lemma 5.5, symmetric thin step: the inclusion representative

A renamed copy of `section5_uh_final_inclusion_rep`, with its conclusion named by the definition
`section5_uh_symthin_incl_prop` (constant `CI` before the configuration): the inclusion Hölder estimate at exponent `β`, the boundary and
placement bridges and the `L^∞` bound give a representative `vM` of `u₋`, continuous on each `closure Dᵢ`, with
`|vM| ≤ Aφ` on `Dᵢ` and `[vM]_{β,Dᵢ} ≤ CI / kᵢ · Aφ`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

/-- The conclusion of the inclusion-representative lemma for a fixed constant `CI`. -/
def section5_uh_symthin_incl_prop (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω) (γ₀ CI : ℝ) : Prop :=
    ∀ (R₀ : ℝ) (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    (∀ i, Section3.section3Graph 0 Q 0 R₀ h i ⊆ frontier (B i : Set (EuclideanSpace ℝ (Fin n)))) →
    ∀ (ε : ℝ) (hε : 0 < ε) (a : EuclideanSpace ℝ (Fin n))
      (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
    (∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) ''
          (B i : Set (EuclideanSpace ℝ (Fin n)))) →
    ∀ (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
      (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
      (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
      (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
      (γ : ℝ) (hγ : 0 < γ), γ₀ ≤ γ →
    ∀ (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i),
    ∀ (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
      (f : EuclideanSpace ℝ (Fin n) → ℝ),
    f =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))] (φ : EuclideanSpace ℝ (Fin n) → ℝ) →
    (∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ O ∧
      ContDiffOn ℝ 1 f O ∧ ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ f) O) →
    ∀ (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
    Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u →
    ∃ vM : EuclideanSpace ℝ (Fin n) → ℝ,
      vM =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)]
        (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      (∀ i, ContinuousOn vM (closure (D i : Set (EuclideanSpace ℝ (Fin n))))) ∧
      (∀ i, ∀ x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))),
        |vM x| ≤ (section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f).toReal) ∧
      ∀ i, section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n))) vM ≤
        ENNReal.ofReal (CI / k i * (section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f).toReal)

theorem section5_uh_symthin_inclusion_rep
    (hTi : section2_inclusion_holder_statement)
    (n : ℕ) (hn : 2 ≤ n) (σ β : ℝ≥0) (hβ : 0 < β) (hβσ : β ≤ σ) (hσ_lt : σ < 1)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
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
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω) :
    ∃ CI : ℝ, 0 < CI ∧ section5_uh_symthin_incl_prop n hn β B Ω hΩ_bounded hΩ_lipschitz γ₀ CI := by
  have hβ1 : β < 1 := lt_of_le_of_lt hβσ hσ_lt
  have hB_c1β : ∀ i, section2_has_c1beta_boundary β (B i) := fun i =>
    section5_c2sigma_chart_c1beta_boundary n σ β hβ1.le (B i) (hB_c2σ i)
  have hΩ_c1β : section2_has_c1beta_boundary β Ω := section5_c11_c1beta_boundary n β hβ1.le Ω hΩ_c11
  obtain ⟨CI, hCI, hTi'⟩ := hTi n hn β hβ hβ1 γ₀ hγ₀ B hB_c1β
  refine ⟨CI, hCI, ?_⟩
  unfold section5_uh_symthin_incl_prop
  intro R₀ Q h hfaces ε hε a D hplacement hD_lipschitz hD_inside hclearance hgap_value γ hγ hγ_lower
    k hk φ f hf hf_c11 u hsol
  obtain ⟨hD_domain, -, hD_rigid⟩ :=
    section5_placement_transport n R₀ ε a Q h B D hB_domain hfaces hplacement
  obtain ⟨hf_c1β, hAφ_lt⟩ := section5_c11_datum_boundary_norm n β hβ1.le Ω hΩ_bounded f hf_c11
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f).toReal :=
    ⟨_, rfl⟩
  rw [← hA]
  have hA0 : 0 ≤ A := hA ▸ ENNReal.toReal_nonneg
  have hAφ_eq : section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f = ENNReal.ofReal A := by
    rw [hA, ENNReal.ofReal_toReal hAφ_lt.ne]
  have hess := (section5_ess_sup_le_sup n Ω φ f hf).trans hAφ_eq.le
  obtain ⟨vM, hvMae, hvM⟩ := hTi' (fun _ => LinearIsometryEquiv.refl ℝ _)
    (fun i => a + (if i = 0 then ε / 2 else -ε / 2) •
      Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) D hD_rigid Ω
    hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hΩ_domain hD_domain ⟨ε, hε, hgap_value⟩
    hΩ_c1β γ hγ hγ_lower k hk φ f hf hf_c1β u hsol
  have hlinf := section2_linf_bound_of_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ hΩ_domain hD_domain γ hγ k hk φ u hsol
  dsimp only at hlinf
  obtain ⟨-, hlinf⟩ := hlinf
  refine ⟨vM, hvMae, fun i => (hvM i).1, ?_, ?_⟩
  · intro i
    have hDV : (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1 := by
      intro x hx
      fin_cases i
      · exact Or.inl hx
      · exact Or.inr hx
    exact section5_uh_symthin_abs_le_of_eLpNorm (D i).isOpen ((hvM i).1.mono subset_closure)
      (ae_restrict_of_ae_restrict_of_subset hDV hvMae) hA0
      ((eLpNorm_mono_measure _ (Measure.restrict_mono hDV le_rfl)).trans (hlinf.trans hess))
  · intro i
    refine (hvM i).2.trans ?_
    refine (mul_le_mul_of_nonneg_left hess zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (div_nonneg hCI.le (hk i).le)]

end PaperFormalization.Internal

end
