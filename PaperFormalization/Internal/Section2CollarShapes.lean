module

public import PaperFormalization.Internal.Section2CollarShapesStatement
import PaperFormalization.Internal.Section2CollarShapesLocal
import PaperFormalization.Internal.Section2CollarShapesFlat
import PaperFormalization.Internal.Section2CollarShapesComponent
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Section 2 matrix Hölder estimate: collar shapes

`section2_collar_shapes` proves `section2_collar_shapes_statement`: the collar shapes are the components
of `B(0,R) \ closure B` through the exterior patches at the centres of a finite cover of `∂B`, and `r₀`
is a quarter of a Lebesgue number of that cover. -/

set_option autoImplicit false

public section

open Set
open scoped NNReal

namespace PaperFormalization.Internal

/-- Collar shapes. -/
theorem section2_collar_shapes : section2_collar_shapes_statement := by
  intro n β B hBb hB
  by_cases hfr : frontier (B : Set (EuclideanSpace ℝ (Fin n))) = ∅
  · refine ⟨1, 0, fun l => l.elim0, one_pos, fun l => l.elim0, ?_⟩
    intro x₀ hx₀
    rw [hfr] at hx₀
    exact absurd hx₀ (Set.notMem_empty x₀)
  have hβn : β ≤ 1 ∨ n ≤ 1 := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hfr (section2_collar_frontier_eq_empty_of_one_lt (by omega) h.1 hBb hB)
  obtain ⟨x₁, hx₁⟩ := Set.nonempty_iff_ne_empty.mpr hfr
  obtain ⟨-, -, Q₀, -⟩ := hB x₁ hx₁
  obtain ⟨R₀, hR₀⟩ := hBb.closure.exists_norm_le
  set R : ℝ := |R₀| + 3 with hR_def
  have hR : |R₀| + 3 ≤ R := le_refl _
  have hR0 : 0 < R := by positivity
  have hR₀' : ∀ z ∈ closure (B : Set (EuclideanSpace ℝ (Fin n))), ‖z‖ ≤ |R₀| :=
    fun z hz => (hR₀ z hz).trans (le_abs_self R₀)
  have hloc : ∀ x ∈ frontier (B : Set (EuclideanSpace ℝ (Fin n))),
      section2CollarPatchAt β (B : Set (EuclideanSpace ℝ (Fin n))) x := by
    intro x hx
    obtain ⟨r, hr, Q, f, hf0, hf, hfH, hchart⟩ := hB x hx
    exact section2_collar_local_patch hr Q hf0 hf hfH hchart
  have hloc' := hloc
  unfold section2CollarPatchAt at hloc'
  choose ρ hρ W _ hWc hWsub hWball hWfr _ using hloc'
  set U := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ closure (B : Set (EuclideanSpace ℝ (Fin n)))
    with hU_def
  have hUo : IsOpen U := Metric.isOpen_ball.sdiff isClosed_closure
  have hcpt : IsCompact (frontier (B : Set (EuclideanSpace ℝ (Fin n)))) :=
    hBb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover
    (fun i : frontier (B : Set (EuclideanSpace ℝ (Fin n))) => Metric.ball (i : EuclideanSpace ℝ (Fin n)) (ρ i i.2))
    (fun i => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ x hx)⟩)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hcpt
    (c := fun i : t => Metric.ball ((i : frontier (B : Set (EuclideanSpace ℝ (Fin n)))) : EuclideanSpace ℝ (Fin n))
      (ρ i.1 i.1.2))
    (fun i => Metric.isOpen_ball) (by
      intro x hx
      have hx' := ht hx
      simp only [Set.mem_iUnion] at hx' ⊢
      obtain ⟨i, hi, hxi⟩ := hx'
      exact ⟨⟨i, hi⟩, hxi⟩)
  -- base points and components
  have hWU : ∀ i : frontier (B : Set (EuclideanSpace ℝ (Fin n))), W i i.2 ⊆ U := by
    intro i v hv
    refine ⟨?_, (hWsub i i.2 hv).1⟩
    have hvz := Metric.mem_ball.mp (hWsub i i.2 hv).2
    have hz0 := hR₀' i (frontier_subset_closure i.2)
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' v (i : EuclideanSpace ℝ (Fin n))
    rw [← dist_eq_norm] at this
    linarith
  let p : frontier (B : Set (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n) :=
    fun i => (hWc i i.2).nonempty.some
  have hpW : ∀ i : frontier (B : Set (EuclideanSpace ℝ (Fin n))), p i ∈ W i i.2 := fun i => (hWc i i.2).nonempty.some_mem
  let K' : frontier (B : Set (EuclideanSpace ℝ (Fin n))) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i => connectedComponentIn U (p i)
  have hWK : ∀ i : frontier (B : Set (EuclideanSpace ℝ (Fin n))), W i i.2 ⊆ K' i := fun i =>
    (hWc i i.2).isPreconnected.subset_connectedComponentIn (hpW i) (hWU i)
  have hKU : ∀ i : frontier (B : Set (EuclideanSpace ℝ (Fin n))), K' i ⊆ U := fun i => connectedComponentIn_subset _ _
  have hKcB : ∀ i : frontier (B : Set (EuclideanSpace ℝ (Fin n))), Disjoint (K' i) (closure (B : Set (EuclideanSpace ℝ (Fin n)))) := fun i =>
    Set.disjoint_left.mpr fun w hw hwB => (hKU i hw).2 hwB
  have hprop : ∀ i : frontier (B : Set (EuclideanSpace ℝ (Fin n))),
      Bornology.IsBounded (K' i) ∧ IsConnected (K' i) ∧
      Section2.section2_has_c1beta_boundary β ⟨K' i, hUo.connectedComponentIn⟩ ∧
      Disjoint (K' i) (closure (B : Set (EuclideanSpace ℝ (Fin n)))) := fun i =>
    ⟨Metric.isBounded_ball.subset ((hKU i).trans Set.sdiff_subset),
      isConnected_connectedComponentIn_iff.mpr (hWU i (hpW i)),
      section2_collar_component_boundary hβn B.isOpen hR₀' hR hR0 Q₀ hloc (p i), hKcB i⟩
  refine ⟨δ / 4, t.card, fun l => ⟨K' (t.equivFin.symm l), hUo.connectedComponentIn⟩,
    by positivity, fun l => hprop _, ?_⟩
  intro x₀ hx₀
  obtain ⟨i, hi⟩ := hleb x₀ hx₀
  have hl : t.equivFin.symm (t.equivFin i) = i := Equiv.symm_apply_apply _ _
  have h4 : 4 * (δ / 4) = δ := by ring
  refine ⟨t.equivFin i, ?_, ?_⟩
  · show Metric.ball x₀ (4 * (δ / 4)) \ closure (B : Set (EuclideanSpace ℝ (Fin n))) ⊆
      K' (t.equivFin.symm (t.equivFin i)).1
    rw [hl, h4]
    rintro w ⟨hw, hwB⟩
    exact hWK i.1 (hWball i.1 i.1.2 w hwB (hi hw))
  · show frontier (B : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x₀ (4 * (δ / 4)) ⊆
      frontier (K' (t.equivFin.symm (t.equivFin i)).1)
    rw [hl, h4]
    rintro z ⟨hzB, hz⟩
    have hzcl : z ∈ closure (K' i.1) := closure_mono (hWK i.1) (hWfr i.1 i.1.2 ⟨hzB, hi hz⟩)
    rw [hUo.connectedComponentIn.frontier_eq]
    exact ⟨hzcl, fun hzK => Set.disjoint_left.mp (hKcB i.1) hzK (frontier_subset_closure hzB)⟩

end PaperFormalization.Internal

end
