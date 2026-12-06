module

public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Internal.Section2PhaseGeometry

/-! # The literal energy -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace PaperFormalization.Section2

noncomputable def energy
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
    (γ : ℝ) (_hγ : 0 < γ)
    (k : Fin 2 → ℝ) (_hk : ∀ i, 0 < k i)
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))) : ℝ :=
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  let g := Internal.section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
  let Tplus := boundary_trace n hn U g.1.1 g.1.2
  let Tminus := boundary_trace n hn V g.2.1 g.2.2
  let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
  (∫ x, ‖u.val.fst.snd x‖ ^ 2 ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) +
    (∑ i : Fin 2,
      ∫ x, k i * ‖u.val.snd.snd x‖ ^ 2 ∂volume.restrict ((D i) : Set (EuclideanSpace ℝ (Fin n)))) +
    ∑ i : Fin 2, γ⁻¹ *
      ∫ x, |Tplus up x - Tminus um x| ^ 2 ∂σ (D i)

end PaperFormalization.Section2

end
