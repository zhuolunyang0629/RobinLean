module

public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Internal.Section2PhaseGeometry
import PaperFormalization.Internal.Section5UHLocalTrace
import PaperFormalization.Internal.Section2PhaseBoundary

/-! # Lemma 5.5, inclusion gradient assembly: one-sided traces on `∂Dᵢ`

The local trace identification (`section5_local_trace_continuous`) on the exterior phase `U` and on `V = D₀ ⊔ D₁`, with `Γ = ∂Dᵢ`
and an open set avoiding `∂Ω` and `closure Dⱼ`, identifies the two phase traces with `vPlus` and `vM`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators
open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal

theorem section5_inclusion_trace_plus
    (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))
    (vPlus : EuclideanSpace ℝ (Fin n) → ℝ)
    (hvPc : ∀ i, ContinuousOn vPlus (((Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) ∪
        frontier (D i : Set (EuclideanSpace ℝ (Fin n)))))
    (hvPae : vPlus =ᵐ[volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))]
        (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (i : Fin 2) :
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩
    let g := Internal.section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
    let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
    (boundary_trace n hn U g.1.1 g.1.2 up : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (D i : Set (EuclideanSpace ℝ (Fin n))))] vPlus := by
  intro U g up
  have hcldis := section2_closure_inclusions_disjoint n Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap
  have hfo := section2_frontier_outer_disjoint n Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap
  have hUf := section2_frontier_outer_phase_subset n Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap
  have hDU := section2_frontier_inclusion_subset_outer n Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap i
  have hdis : ∀ l, l ≠ i →
      Disjoint (closure (D i : Set (EuclideanSpace ℝ (Fin n)))) (closure (D l : Set _)) := by
    intro l hl
    fin_cases i <;> fin_cases l
    · exact (hl rfl).elim
    · exact hcldis
    · exact hcldis.symm
    · exact (hl rfl).elim
  have hfi : frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      frontier (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ frontier (D 1 : Set _) := by
    intro x hx
    fin_cases i
    · exact Or.inl hx
    · exact Or.inr hx
  let O : Set (EuclideanSpace ℝ (Fin n)) := (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))ᶜ ∩
    ⋂ l, ⋂ (_ : l ≠ i), (closure (D l : Set (EuclideanSpace ℝ (Fin n))))ᶜ
  have hO : IsOpen O := isClosed_frontier.isOpen_compl.inter
    (isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ => isClosed_closure.isOpen_compl)
  have hΓO : frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ O := by
    intro x hx
    refine ⟨fun hxΩ => Set.disjoint_left.mp hfo hxΩ (hfi hx), ?_⟩
    simp only [Set.mem_iInter, Set.mem_compl_iff]
    intro l hl hxl
    exact Set.disjoint_left.mp (hdis l hl) (frontier_subset_closure hx) hxl
  have hsubO : closure (U : Set (EuclideanSpace ℝ (Fin n))) ∩ O ⊆
      ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) ∪
        frontier (D i : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro x ⟨hxc, hxO⟩
    rw [closure_eq_self_union_frontier] at hxc
    rcases hxc with hxU | hxf
    · exact Or.inl hxU
    · right
      have hxO2 := hxO.2
      simp only [Set.mem_iInter, Set.mem_compl_iff] at hxO2
      have hkey : ∀ l, x ∈ frontier (D l : Set (EuclideanSpace ℝ (Fin n))) →
          x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))) := by
        intro l hl
        by_cases h : l = i
        · exact h ▸ hl
        · exact (hxO2 l h (frontier_subset_closure hl)).elim
      rcases hUf hxf with hxΩ | hx01
      · exact (hxO.1 hxΩ).elim
      · rcases hx01 with h0 | h1
        · exact hkey 0 h0
        · exact hkey 1 h1
  exact section5_local_trace_continuous n hn U g.1.1 g.1.2
    (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) up vPlus isClosed_frontier hDU
    ⟨O, hO, hΓO, (hvPc i).mono hsubO⟩ hvPae

theorem section5_inclusion_trace_minus
    (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))
    (vM : EuclideanSpace ℝ (Fin n) → ℝ)
    (hvMc : ∀ i, ContinuousOn vM (closure (D i : Set (EuclideanSpace ℝ (Fin n)))))
    (hvMae : vM =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)]
      (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (i : Fin 2) :
    let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
    let g := Internal.section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
    let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
    (boundary_trace n hn V g.2.1 g.2.2 um : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (D i : Set (EuclideanSpace ℝ (Fin n))))] vM := by
  intro V g um
  have hcldis := section2_closure_inclusions_disjoint n Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap
  have hDV := section2_frontier_inclusion_subset_union n Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap i
  have hdis : ∀ l, l ≠ i →
      Disjoint (closure (D i : Set (EuclideanSpace ℝ (Fin n)))) (closure (D l : Set _)) := by
    intro l hl
    fin_cases i <;> fin_cases l
    · exact (hl rfl).elim
    · exact hcldis
    · exact hcldis.symm
    · exact (hl rfl).elim
  let O : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋂ l, ⋂ (_ : l ≠ i), (closure (D l : Set (EuclideanSpace ℝ (Fin n))))ᶜ
  have hO : IsOpen O :=
    isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ => isClosed_closure.isOpen_compl
  have hΓO : frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ O := by
    intro x hx
    simp only [O, Set.mem_iInter, Set.mem_compl_iff]
    intro l hl hxl
    exact Set.disjoint_left.mp (hdis l hl) (frontier_subset_closure hx) hxl
  have hsubO : closure (V : Set (EuclideanSpace ℝ (Fin n))) ∩ O ⊆
      closure (D i : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro x ⟨hxc, hxO⟩
    have hxc' : x ∈ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := hxc
    rw [closure_union] at hxc'
    simp only [O, Set.mem_iInter, Set.mem_compl_iff] at hxO
    have hkey : ∀ l, x ∈ closure (D l : Set (EuclideanSpace ℝ (Fin n))) →
        x ∈ closure (D i : Set (EuclideanSpace ℝ (Fin n))) := by
      intro l hl
      by_cases h : l = i
      · exact h ▸ hl
      · exact (hxO l h hl).elim
    rcases hxc' with h0 | h1
    · exact hkey 0 h0
    · exact hkey 1 h1
  exact section5_local_trace_continuous n hn V g.2.1 g.2.2
    (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) um vM isClosed_frontier hDV
    ⟨O, hO, hΓO, (hvMc i).mono hsubO⟩ hvMae

end PaperFormalization.Internal

end
