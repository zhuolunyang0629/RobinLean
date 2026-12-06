module

public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Internal.Section2PhaseGeometry
public import PaperFormalization.Internal.Section2AdequacyHelpers

set_option autoImplicit false

public section

open MeasureTheory
open scoped BigOperators ContDiff
open PaperFormalization.Section2

namespace PaperFormalization.Internal

theorem section2_subsolution_clauses_of_solution_clauses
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
    (γ : ℝ) (k : Fin 2 → ℝ)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : f =ᵐ[((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))))]
        (φ : EuclideanSpace ℝ (Fin n) → ℝ))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))) :
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩
    let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
    let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    let g := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz
      hD_lipschitz hD_inside hclearance hgap
    let Tplus := boundary_trace n hn U g.1.1 g.1.2
    let Tminus := boundary_trace n hn V g.2.1 g.2.2
    let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
    let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
    (Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω] φ →
    (∀ v : ↥(Sobolev.h1_subspace U),
      (Tplus v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω]
        (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) →
      (∫ x, inner ℝ (u.val.fst.snd x) (v.val.snd x) ∂volume.restrict
          (U : Set (EuclideanSpace ℝ (Fin n)))) +
        (∑ i : Fin 2, γ⁻¹ *
          ∫ x, (Tplus up x - Tminus um x) * Tplus v x ∂σ (D i)) = 0) →
    (∀ w : ↥(Sobolev.h1_subspace V),
      (∑ i : Fin 2,
        ∫ x, k i * inner ℝ (u.val.snd.snd x) (w.val.snd x) ∂volume.restrict
          ((D i) : Set (EuclideanSpace ℝ (Fin n)))) -
        (∑ i : Fin 2, γ⁻¹ *
          ∫ x, (Tplus up x - Tminus um x) * Tminus w x ∂σ (D i)) = 0) →
    (∀ᵐ x ∂σ Ω, Tplus up x ≤ f x) ∧
    (∀ v : ↥(Sobolev.h1_subspace U),
      (∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ v.val.fst x) →
      (Tplus v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω]
        (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) →
      (∫ x, inner ℝ (u.val.fst.snd x) (v.val.snd x) ∂volume.restrict
          (U : Set (EuclideanSpace ℝ (Fin n)))) +
        (∑ i : Fin 2, γ⁻¹ *
          ∫ x, (Tplus up x - Tminus um x) * Tplus v x ∂σ (D i)) ≤ 0) ∧
    (∀ w : ↥(Sobolev.h1_subspace V),
      (∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ w.val.fst x) →
      (∑ i : Fin 2,
        ∫ x, k i * inner ℝ (u.val.snd.snd x) (w.val.snd x) ∂volume.restrict
          ((D i) : Set (EuclideanSpace ℝ (Fin n)))) -
        (∑ i : Fin 2, γ⁻¹ *
          ∫ x, (Tplus up x - Tminus um x) * Tminus w x ∂σ (D i)) ≤ 0) := by
  intro U V σ g Tplus Tminus up um houter hU hV
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [houter, hf] with x hxφ hxf
    rw [hxφ, hxf]
  · intro v _ hzero
    exact (hU v hzero).le
  · intro w _
    exact (hV w).le

end PaperFormalization.Internal

end
