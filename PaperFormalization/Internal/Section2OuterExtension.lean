module

public import PaperFormalization.Internal.TraceLocality
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Internal.Section2PhaseGeometry

/-!
# An outer-boundary extension into the piecewise H¹ space

Restrict an H¹ function to the exterior phase and use zero on the inclusion
phase. The explicit frontier inclusion and trace locality identify its outer
trace. The quarantined Section 2 literal definitions are not imported.
-/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

/-- Every global H¹ trace is realized by an exterior/zero piecewise H¹ pair. -/
theorem section2_exists_outer_extension_of_frontier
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
    (hΩU : frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆
      frontier ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)))
    (w : ↥(h1_subspace Ω)) :
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩
    let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    let g := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
    let Tplus := Section2.boundary_trace n hn U g.1.1 g.1.2
    ∃ u : ↥(piecewise_h1_subspace Ω (D 0) (D 1)),
      (Tplus (⟨u.val.fst, u.property.1⟩ : ↥(h1_subspace U)) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω]
        (Section2.boundary_trace n hn Ω hΩ_bounded hΩ_lipschitz w : EuclideanSpace ℝ (Fin n) → ℝ) := by
  dsimp only
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
  let g := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
  have hUΩ : U ≤ Ω := fun _ hx => hx.1
  exact (exists_h1_restriction_clm hUΩ).elim fun R hR => by
    let u : piecewise_h1_subspace Ω (D 0) (D 1) :=
      ⟨WithLp.toLp 2 ((R w).val, 0), (R w).property, (h1_subspace (D 0 ⊔ D 1)).zero_mem⟩
    refine ⟨u, ?_⟩
    change (Section2.boundary_trace n hn U g.1.1 g.1.2 (R w) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))]
      (Section2.boundary_trace n hn Ω hΩ_bounded hΩ_lipschitz w : EuclideanSpace ℝ (Fin n) → ℝ)
    have h := boundary_trace_ae_eq_of_le hn hUΩ g.1.1 g.1.2 hΩ_bounded hΩ_lipschitz w (R w) (hR.2 w).1
    have hinter : frontier (U : Set (EuclideanSpace ℝ (Fin n))) ∩
        frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) = frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      Set.inter_eq_right.mpr hΩU
    simpa only [hinter] using h

end PaperFormalization.Internal

end
