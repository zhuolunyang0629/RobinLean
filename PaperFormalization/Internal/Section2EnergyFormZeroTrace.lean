module

public import PaperFormalization.Internal.Section2EnergyFormMaps
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Internal.Section2PhaseGeometry

/-! # The closed zero outer trace variation space -/

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Section2

namespace PaperFormalization.Internal

/-- The literal zero outer trace condition is a closed linear subspace. -/
theorem section2_exists_zero_outer_trace_subspace_of_frontier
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
      frontier ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))) :
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩
    let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
    let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    let g := PaperFormalization.Internal.section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
    let Tplus := boundary_trace n hn U g.1.1 g.1.2
    let Tminus := boundary_trace n hn V g.2.1 g.2.2
    let P := ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))
    ∃ Z : ClosedSubmodule ℝ P, ∀ z : P, z ∈ Z ↔
      (Tplus ⟨z.val.fst, z.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω] 0 := by
  dsimp only
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  let g := PaperFormalization.Internal.section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
  let Tplus := boundary_trace n hn U g.1.1 g.1.2
  let Tminus := boundary_trace n hn V g.2.1 g.2.2
  let P := ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))
  let A := Section2EnergyForm.plus Ω D
  exact (exists_lp_restriction_clm (E := ℝ)
    (show σ Ω ≤ σ U from Measure.restrict_mono hΩU le_rfl)).elim fun R hR => by
      let F : P →L[ℝ] Lp ℝ 2 (σ Ω) := R.comp (Tplus.comp A)
      let Z : ClosedSubmodule ℝ P := ⟨F.ker, F.isClosed_ker⟩
      refine ⟨Z, ?_⟩
      intro z
      change F z = 0 ↔ _
      have hz := hR.2 (Tplus (A z))
      constructor
      · intro h
        have hzero : (F z : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω] 0 := by
          rw [h]
          exact Lp.coeFn_zero _ _ _
        exact hz.symm.trans hzero
      · intro h
        apply Lp.ext
        exact hz.trans (h.trans (Lp.coeFn_zero _ _ _).symm)

end PaperFormalization.Internal

end
