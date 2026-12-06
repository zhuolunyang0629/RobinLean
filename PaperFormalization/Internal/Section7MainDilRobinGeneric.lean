module

public import PaperFormalization.Internal.Section7MainDilRobinCore
public import PaperFormalization.Internal.Section7MainDilRobinStatements
public import PaperFormalization.Internal.Section7MainDilRobinOfGeneric
public import PaperFormalization.Internal.Section2PhaseBoundary

/-! # The Robin dilation statement: `t7_robin_dilation_of_transport_statement`

The generic dilation of Robin solutions (`section7_dilrobin_generic_of_transport`) is the phase-wise core
`section7_dilrobin_core` on `U = Ω \ closure (D₀ ∪ D₁)`, `V = D₀ ∪ D₁` (geometry `section2_phase_geometry`,
frontier inclusions `section2_frontier_*`), and the Robin dilation statement is its specialization
`section7_t7_robin_dilation_of_generic`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal

/-- The exterior phase of the dilated configuration is the dilated exterior phase. -/
theorem section7_dilrobin_outer_image {d : ℕ} (μ : ℝ) (hμ : 0 < μ)
    (Ω Ω' : Set (EuclideanSpace ℝ (Fin d))) (D D' : Fin 2 → Set (EuclideanSpace ℝ (Fin d)))
    (hΩ' : Ω' = (fun x => μ • x) '' Ω) (hD' : ∀ i, D' i = (fun x => μ • x) '' D i) :
    Ω' \ closure (D' 0 ∪ D' 1) = (fun x => μ • x) '' (Ω \ closure (D 0 ∪ D 1)) := by
  rw [hΩ', hD' 0, hD' 1, ← Set.image_union, ← (isHomeomorph_smul₀ hμ.ne').image_closure,
    Set.image_sdiff (smul_right_injective _ hμ.ne')]

/-- The Robin dilation statement (generic part) from the `H¹`/trace dilation statement. -/
theorem section7_dilrobin_generic_of_transport : section7_dilrobin_generic_of_transport_statement := by
  intro hA1 n hn μ hμ Ω Ω' D D' hΩb hΩl hDl hDi hcl hgap hΩb' hΩl' hDl' hDi' hcl' hgap' hΩ' hD'
    γ hγ hγ' k hk φ φ' hφ u hu
  have g := section2_phase_geometry n Ω D hΩb hΩl hDl hDi hcl hgap
  have g' := section2_phase_geometry n Ω' D' hΩb' hΩl' hDl' hDi' hcl' hgap'
  have hU' := section7_dilrobin_outer_image μ hμ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (Ω' : Set (EuclideanSpace ℝ (Fin n))) (fun i => (D i : Set (EuclideanSpace ℝ (Fin n))))
    (fun i => (D' i : Set (EuclideanSpace ℝ (Fin n)))) hΩ' hD'
  have hV' : ((D' 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D' 1) =
      (fun x => μ • x) '' ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
    rw [hD' 0, hD' 1, Set.image_union]
  have hDsub : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
    intro i
    fin_cases i
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  have h := section7_dilrobin_core hA1 n hn μ hμ Ω Ω'
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
    ⟨(Ω' : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D' 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D' 1),
      Ω'.isOpen.sdiff isClosed_closure⟩
    (D 0 ⊔ D 1) (D' 0 ⊔ D' 1) D D' g.1.1 g.1.2 g'.1.1 g'.1.2 g.2.1 g.2.2 g'.2.1 g'.2.2 hU' hV' hΩ' hD'
    (section2_frontier_outer_subset n Ω D hΩb hΩl hDl hDi hcl hgap)
    (section2_frontier_inclusion_subset_outer n Ω D hΩb hΩl hDl hDi hcl hgap)
    (section2_frontier_inclusion_subset_union n Ω D hΩb hΩl hDl hDi hcl hgap) hDsub
    γ k φ φ' hφ ⟨u.val.fst, u.property.1⟩ ⟨u.val.snd, u.property.2⟩ hu.1 hu.2.1 hu.2.2
  refine ⟨⟨WithLp.toLp 2 (h.choose.val, h.choose_spec.choose.val),
    ⟨h.choose.property, h.choose_spec.choose.property⟩⟩, ?_, h.choose_spec.choose_spec.1⟩
  exact ⟨h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2.1,
    h.choose_spec.choose_spec.2.2.2⟩

/-- **The Robin dilation statement**, exactly `t7_robin_dilation_of_transport_statement`. -/
theorem section7_t7_robin_dilation_of_transport : t7_robin_dilation_of_transport_statement :=
  fun hA1 => section7_t7_robin_dilation_of_generic (section7_dilrobin_generic_of_transport hA1)

end PaperFormalization.Internal

end
