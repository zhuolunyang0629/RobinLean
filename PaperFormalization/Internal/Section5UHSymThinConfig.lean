module

public import PaperFormalization.Internal.Section5UHSymThinDefs
public import PaperFormalization.Internal.Section5UHSymThinIncl
public import PaperFormalization.Internal.Section5UHSymThinAux
public import PaperFormalization.Internal.Section5UHSymThinZero
public import PaperFormalization.Internal.Section5UHSymThinWork
public import PaperFormalization.Internal.Section5UHDimensionalReductionExplicit
public import PaperFormalization.Internal.Section5UHGlobalLocal
public import PaperFormalization.Internal.Section5UHGraphReflection
public import PaperFormalization.Internal.Section5UHOddRepresentative
public import PaperFormalization.Internal.Section5GraphRebudget
public import PaperFormalization.Internal.Section5UHBridgeBoundary
public import PaperFormalization.Internal.Section5UHBridgeC11Datum
public import PaperFormalization.Internal.Section5UHBridgePlacement
public import PaperFormalization.Internal.Section2LinfBound
public import Mathlib.Tactic.Linarith

/-! # Lemma 5.5, symmetric thin step: one configuration

`section5_uh_symthin_config`: for fixed `γ`, the exponent `βγ ≤ σ` of the symmetric thin plus-phase estimate and constant `CA`, every `β ≤ βγ` and
every thin threshold `η ≤ min (R₀/4) (R₀²/16)`, the configuration body holds with
`C = 1 + Dm · (C10 · (CA · (1 + CI/k₀ · (2 + M₀ + M₁))))` (all constants chosen before `γ`). Route:
the `C¹` representative `v` of `u₊` from the thick-gap plus-phase estimate at `η = ε` (only the representative is used);
the odd representative lemma on `U` makes `v` odd; the inclusion Hölder estimate gives `vM`; the explicit dimensional
reduction gives the gap chart `W`; the global-to-local Robin statement gives the local Robin problem with
`gᵢ = vM ∘ faceᵢ`; graph reflection symmetry makes the faces even; contact sidedness, reflection symmetry and oddness give
`gᵢ(0) = 0`; then `section5_uh_symthin_vbound`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section5_uh_symthin_config (hN6 : thick_gap_plus_phase_statement)
    (n : ℕ) (hn : 2 ≤ n)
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
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    (CI : ℝ) (hCI : 0 < CI) (hinc : section5_uh_symthin_incl_prop n hn σ B Ω hΩ_bounded hΩ_lipschitz γ₀ CI)
    (C10 : ℝ) (hC10 : 0 < C10) (hB10 : section5_uh_symthin_b10_prop n R₀ c₁ (1 + M 0 + M 1) C10)
    (Dm : ℝ) (hDm1 : 1 ≤ Dm)
    (hDm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖x - y‖ ≤ Dm)
    (CA : ℝ) (hCA : 0 < CA) (γ : ℝ) (hγ : 0 < γ) (hγγ₀ : γ₀ ≤ γ)
    (βγ : ℝ≥0) (hβγ : 0 < βγ) (hβγσ : βγ ≤ σ)
    (hA : section5_uh_symthin_a4s_body n hn R₀ c₁ σ σ M μ hμ hR₀ hσ hσ_lt CA γ βγ)
    (η : ℝ) (hη1 : η ≤ R₀ / 4) (hη2 : η ≤ R₀ ^ 2 / 16) (β : ℝ≥0) (hββγ : β ≤ βγ) :
    section5_uh_symthin_body n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ M B Ω hΩ_bounded hΩ_lipschitz η β
      (1 + Dm * (C10 * (CA * (1 + CI / k₀ * (2 + M 0 + M 1))))) γ hγ := by
  intro Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hthin a D hplacement hD_lipschitz
    hD_inside hclearance hclearance_one hgap_value U hgap_chart k hk hk_lower SΩ φ f hf hf_c11 u hsol j refl
    hUrefl hoddP hoddM
  have hσ1 : σ ≤ 1 := hσ_lt.le
  have hgeo := section5_graph_norm_rebudget (n - 1) R₀ c₁ c₂ σ M h hR₀ hM hgraphs hnorms
  have hPT := section5_placement_transport n R₀ ε a Q (fun i => (h i).val) B D hB_domain hfaces hplacement
  have hAφ_lt := (section5_c11_datum_boundary_norm n σ hσ1 Ω hΩ_bounded f hf_c11).2
  have hK₀ : 0 ≤ (section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f).toReal :=
    ENNReal.toReal_nonneg
  have hAφ_eq : section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f =
      ENNReal.ofReal (section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f).toReal :=
    (ENNReal.ofReal_toReal hAφ_lt.ne).symm
  have hess := (section5_ess_sup_le_sup n Ω φ f hf).trans hAφ_eq.le
  have hlinf := (section2_linf_bound_of_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ hΩ_domain hPT.1 γ hγ k hk φ u hsol).1
  have hUopen : IsOpen U := Ω.isOpen.sdiff isClosed_closure
  -- the `C¹` representative of `u₊` (thick-gap estimate at `η = ε`; only the representative is used), odd by the odd representative lemma
  have hN6' := (hN6 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω
    hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ ε hε σ hσ le_rfl).choose_spec.2 γ hγ hγγ₀ Q h c₂ hc₂
    hgraphs hnorms hquadratic hcontact hfaces ε hε le_rfl a D hplacement hD_lipschitz hD_inside hclearance
    hclearance_one hgap_value hgap_chart k hk hk_lower φ f hf hf_c11 u hsol
  have hv1 := hN6'.choose_spec.1
  have hv2 := hN6'.choose_spec.2.1
  have hv_abs := section5_uh_symthin_abs_le_of_eLpNorm hUopen hv1.continuousOn hv2 hK₀ (hlinf.trans hess)
  have hv_odd := section5_odd_continuous_representative n a Q j U hN6'.choose u.val.fst.fst hUopen hUrefl
    hv1.continuousOn hv2 hoddP
  -- the inclusion representative (from the Section 2 inclusion Hölder estimate)
  have hI := hinc R₀ Q (fun i => (h i).val) hfaces ε hε a D hplacement hD_lipschitz hD_inside hclearance
    hgap_value γ hγ hγγ₀ k hk φ f hf hf_c11 u hsol
  -- the Lipschitz gap chart (explicit dimensional reduction) and the local Robin problem
  have hA3 := section5_dimensional_reduction_explicit n hn γ hγ M hM R₀ hR₀ σ hσ hσ_lt ε hε μ c₁ c₂ hμ hc₁
    hc₂ h hgraphs hnorms a Q
  have hW := hA3.choose_spec.choose_spec.choose_spec.choose
  have hWU : (hA3.choose : Set (EuclideanSpace ℝ (Fin n))) ⊆ U := by
    rw [hW]
    exact hgap_chart
  have hG1 := section5_global_to_local_robin n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
    hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u hsol ε R₀ a Q (fun i => (h i).val) hε hR₀
    (fun i => (hgraphs.1 i).2.2.continuousOn) hgap_chart hPT.2.1 hA3.choose hA3.choose_spec.choose
    hA3.choose_spec.choose_spec.choose hW hI.choose hI.choose_spec.2.1 hI.choose_spec.1
  -- graph reflection symmetry: the faces are even in `t_j`
  have heven := section5_graph_reflection_symmetry n R₀ ε a Q (fun i => (h i).val) U hR₀ hε
    (fun i => (hgraphs.1 i).2.2.continuousOn)
    (fun t ht => by linarith only [hgraphs.2.1 t ht, mul_nonneg hc₁.le (sq_nonneg ‖t‖)]) hgap_chart
    (section5_uh_symthin_graph_disjoint (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (fun i => (D i : Set (EuclideanSpace ℝ (Fin n)))) hPT.2.1) j hUrefl
  -- contact sidedness, reflection and oddness: the face data vanish at the contact
  have hg0 := section5_uh_symthin_face_zero hn σ hR₀ hc₁ hc₂ B
    (fun i => section5_c2sigma_chart_c1beta_boundary n σ σ hσ1 (B i) (hB_c2σ i)) Q (fun i => (h i).val)
    hgraphs hcontact hfaces a D hplacement j heven hI.choose u.val.snd.fst hI.choose_spec.2.1
    hI.choose_spec.1 hoddM
  have hg := section5_uh_symthin_datum σ hσ1 hM hK₀ hCI hk₀ a Q (fun i => (h i).val) hgeo
    (fun i => (D i : Set (EuclideanSpace ℝ (Fin n)))) hPT.2.1 k hk_lower hI.choose hI.choose_spec.2.1
    hI.choose_spec.2.2.1 hI.choose_spec.2.2.2
  have hcg : 1 ≤ 1 + CI / k₀ * (2 + M 0 + M 1) := le_add_of_nonneg_right
    (mul_nonneg (div_nonneg hCI.le hk₀.le) (add_nonneg (add_nonneg zero_le_two (hM 0)) (hM 1)))
  refine ⟨hN6'.choose, hv1, hv2, ?_⟩
  refine le_of_le_of_eq (section5_uh_symthin_vbound hn hσ hσ_lt hμ hR₀ hβγ hβγσ hββγ hA hB10 hCA hC10 hDm1 hε
    (hthin.trans_le hη1) (hthin.le.trans hη2) h hgeo hnorms hquadratic a Q hA3.choose hA3.choose_spec.choose
    hA3.choose_spec.choose_spec.choose hW _ hG1.choose hG1.choose_spec.2 U Ω hWU Set.sdiff_subset hDm
    hN6'.choose hv1 (Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hWU hv2)
      hG1.choose_spec.1.symm) hK₀
    hcg hv_abs hg0 hg j heven hv_odd) (congrArg _ hAφ_eq.symm)

end PaperFormalization.Internal

end
