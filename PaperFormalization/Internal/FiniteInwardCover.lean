module

public import PaperFormalization.Frozen.LipschitzBoundary
import PaperFormalization.Internal.InwardBoundaryShift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Finite inward boundary covers

Compactness of the frontier selects finitely many boundary charts whose smaller
balls, together with the domain, cover its closure. Each selected chart retains
its actual unit inward direction and uniform positive shift range on the larger
ball, with no restriction on whether the frontier is empty.
-/

set_option autoImplicit false

public section

open scoped Topology

namespace PaperFormalization.Internal

/-- A bounded open set with Lipschitz boundary has a finite cover of its closure
by the domain and half-radius boundary balls, with an actual uniform inward-shift
guarantee on each corresponding full-radius ball. -/
theorem exists_finite_inward_boundary_cover
    {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hbounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hboundary : PaperFormalization.Geometry.has_lipschitz_boundary Ω) :
    ∃ m : ℕ,
      ∃ a v : Fin m → EuclideanSpace ℝ (Fin n),
        ∃ ρ η : Fin m → ℝ,
          (∀ i,
            a i ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
            ‖v i‖ = 1 ∧ 0 < ρ i ∧ 0 < η i ∧
            ∀ z ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
                Metric.ball (a i) (ρ i),
              ∀ t ∈ Set.Ioo (0 : ℝ) (η i),
                z + t • v i ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
          closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆
            (Ω : Set (EuclideanSpace ℝ (Fin n))) ∪
              ⋃ i, Metric.ball (a i) (ρ i / 2) := by
  classical
  let A : Set (EuclideanSpace ℝ (Fin n)) :=
    frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hcompact : IsCompact A :=
    hbounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose v hv ρ hρ η hη hshift using fun y : A ↦
    exists_unit_inward_shift_mem_of_mem_closure hboundary y.property
  obtain ⟨I, hcover⟩ := hcompact.elim_nhds_subcover'
    (fun y hy ↦ Metric.ball y (ρ ⟨y, hy⟩ / 2))
    (fun y hy ↦ Metric.ball_mem_nhds y (half_pos (hρ ⟨y, hy⟩)))
  let e : Fin I.card ≃ I := I.equivFin.symm
  let a : Fin I.card → EuclideanSpace ℝ (Fin n) := fun i ↦ (e i).val.val
  let V : Fin I.card → EuclideanSpace ℝ (Fin n) := fun i ↦ v (e i).val
  let R : Fin I.card → ℝ := fun i ↦ ρ (e i).val
  let H : Fin I.card → ℝ := fun i ↦ η (e i).val
  refine ⟨I.card, a, V, R, H, ?_, ?_⟩
  · intro i
    exact ⟨(e i).val.property, hv (e i).val, hρ (e i).val, hη (e i).val,
      hshift (e i).val⟩
  · intro z hz
    rw [closure_eq_self_union_frontier] at hz
    rcases hz with hzinside | hzfrontier
    · exact Or.inl hzinside
    · right
      obtain ⟨y, hyI, hzy⟩ := Set.mem_iUnion₂.mp (hcover hzfrontier)
      refine Set.mem_iUnion.mpr ⟨e.symm ⟨y, hyI⟩, ?_⟩
      change z ∈ Metric.ball (e (e.symm ⟨y, hyI⟩)).val.val
        (ρ (e (e.symm ⟨y, hyI⟩)).val / 2)
      simpa only [e.apply_symm_apply] using hzy

end PaperFormalization.Internal

end
