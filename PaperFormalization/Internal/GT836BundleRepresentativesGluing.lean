module

public import PaperFormalization.Internal.GT836BundleStatements
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Bases

/-! # Gluing of local `C¹` representatives -/

set_option autoImplicit false

public section

open MeasureTheory Filter

namespace PaperFormalization.Internal.GT836Bundle

theorem representatives_gluing : representatives_gluing_statement := by
  intro n I U W f v hWU hcov hC1 hae
  classical
  let w : E n → ℝ := fun x =>
    if h : ∃ i, x ∈ (W i : Set (E n)) then v h.choose x else 0
  have hw : ∀ i, Set.EqOn w (v i) (W i : Set (E n)) := by
    intro i x hx
    have h : ∃ j, x ∈ (W j : Set (E n)) := ⟨i, hx⟩
    simp only [w, dif_pos h]
    have hj := h.choose_spec
    have hopen : IsOpen ((W h.choose : Set (E n)) ∩ (W i : Set (E n))) :=
      (W h.choose).isOpen.inter (W i).isOpen
    have h1 : v h.choose =ᵐ[volume.restrict ((W h.choose : Set (E n)) ∩ (W i : Set (E n)))] f :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (hae _)
    have h2 : v i =ᵐ[volume.restrict ((W h.choose : Set (E n)) ∩ (W i : Set (E n)))] f :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (hae i)
    exact Measure.eqOn_open_of_ae_eq (h1.trans h2.symm) hopen
      ((hC1 _).continuousOn.mono Set.inter_subset_left)
      ((hC1 i).continuousOn.mono Set.inter_subset_right) ⟨hj, hx⟩
  refine ⟨w, ?_, ?_, hw⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hcov x hx
    have h1 : ContDiffAt ℝ 1 (v i) x := (hC1 i).contDiffAt ((W i).isOpen.mem_nhds hi)
    have h2 : ContDiffAt ℝ 1 w x :=
      h1.congr_of_eventuallyEq (Filter.mem_of_superset ((W i).isOpen.mem_nhds hi)
        fun y hy => hw i hy)
    exact h2.contDiffWithinAt
  · have hUeq : (U : Set (E n)) = ⋃ i, (W i : Set (E n)) :=
      Set.Subset.antisymm
        (fun x hx => by
          obtain ⟨i, hi⟩ := hcov x hx
          exact Set.mem_iUnion.2 ⟨i, hi⟩)
        (Set.iUnion_subset fun i => hWU i)
    obtain ⟨T, hT, hTU⟩ :=
      TopologicalSpace.isOpen_iUnion_countable (fun i => (W i : Set (E n))) (fun i => (W i).isOpen)
    have key : ∀ᵐ x ∂volume.restrict (⋃ i ∈ T, (W i : Set (E n))), w x = f x := by
      rw [ae_restrict_biUnion_iff _ hT]
      intro i _
      filter_upwards [ae_restrict_mem (W i).isOpen.measurableSet, hae i] with x hx hxf
      exact (hw i hx).trans hxf
    rw [hTU, ← hUeq] at key
    exact key
end PaperFormalization.Internal.GT836Bundle
