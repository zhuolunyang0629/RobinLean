module

public import PaperFormalization.Internal.Section2InclusionNodesRepresentativesGluing
public import PaperFormalization.Internal.Section2InclusionBlueprintDefs

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => section2_a32_space n
local notation "𝒪" n:arg => section2_a32_opens n

theorem section2_inclusion_glue_estimates
    (n : ℕ) (β : ℝ≥0) (D : Fin 2 → 𝒪 n)
    (hgap : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ (D 0 : Set (𝔼 n)),
      ∀ y ∈ (D 1 : Set (𝔼 n)), η ≤ dist x y)
    (u : 𝔼 n → ℝ) (E : Fin 2 → ℝ≥0∞)
    (hrep : ∀ i, ∃ v : 𝔼 n → ℝ,
      ContinuousOn v (closure (D i : Set (𝔼 n))) ∧
      v =ᵐ[volume.restrict (D i : Set (𝔼 n))] u ∧
      Section3.section3HolderSeminorm β (D i : Set (𝔼 n)) v ≤ E i) :
    ∃ v : 𝔼 n → ℝ,
      v =ᵐ[volume.restrict ((D 0 : Set (𝔼 n)) ∪ D 1)] u ∧
      ∀ i, ContinuousOn v (closure (D i : Set (𝔼 n))) ∧
        Section3.section3HolderSeminorm β (D i : Set (𝔼 n)) v ≤ E i := by
  classical
  let vi : Fin 2 → 𝔼 n → ℝ := fun i => Classical.choose (hrep i)
  have hvi (i : Fin 2) := Classical.choose_spec (hrep i)
  have hcont : ∀ i, ContinuousOn (vi i) (closure (D i : Set (𝔼 n))) :=
    fun i => (hvi i).1
  have hae : ∀ i, vi i =ᵐ[volume.restrict (D i : Set (𝔼 n))] u :=
    fun i => (hvi i).2.1
  obtain ⟨v, hv, hglue⟩ :=
    section2_separated_representatives_gluing n β D hgap u vi hcont hae
  refine ⟨v, hv, fun i => ⟨(hglue i).2.1, ?_⟩⟩
  rw [(hglue i).2.2]
  exact (hvi i).2.2

end PaperFormalization.Internal

end
