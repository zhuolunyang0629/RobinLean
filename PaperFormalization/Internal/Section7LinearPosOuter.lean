module

public import PaperFormalization.Internal.Section7LinearEnergy
public import PaperFormalization.Internal.Section7LinearPosAux
public import PaperFormalization.Internal.Section7LinearSolutionRefl
public import PaperFormalization.Internal.Section2MaximumPrincipleEnergy
public import PaperFormalization.Internal.Section2PhaseFacts
import Mathlib.Tactic.Linarith

/-! # Section 7, Lemma 7.3: zero outer trace of the test function

For `w = v - u` with `Tr v₊ = x_j` and `Tr u₊ = φ = x_j` on `∂Ω`, the test function `ψ = (1_{x_j > 0} w)⁺` has
zero outer trace. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

/-- The test function has zero outer trace. -/
theorem section7_linear_pos_outer (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i) (j : Fin n)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure
        (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (u v w ψ : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))
    (hu : Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u)
    (hφ : (φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure
        (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))] fun x
        => x j)
    (hv3 : (Section2.boundary_trace n hn (⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 :
        Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D hΩ_bounded
        hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.1 (section2_phase_geometry n Ω D
        hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.2 ⟨v.val.fst,
        v.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1)
        : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier ((⟨(Ω : Set
        (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
        (EuclideanSpace ℝ (Fin n))))] fun x => 1 * x j) (hw3 : (Section2.boundary_trace n hn (⟨(Ω :
        Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
        hgap).1.1 (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
        hclearance hgap).1.2 ⟨w.val.fst, w.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier ((⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set
        (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))] fun x
        => (Section2.boundary_trace n hn (⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 :
        Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D hΩ_bounded
        hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.1 (section2_phase_geometry n Ω D
        hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.2 ⟨v.val.fst,
        v.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) x - (Section2.boundary_trace n hn (⟨(Ω : Set
        (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
        hgap).1.1 (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
        hclearance hgap).1.2 ⟨u.val.fst, u.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) x) (hψ3 :
        (Section2.boundary_trace n hn (⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set
        (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D hΩ_bounded
        hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.1 (section2_phase_geometry n Ω D
        hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.2 ⟨ψ.val.fst,
        ψ.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1)
        : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier ((⟨(Ω : Set
        (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
        (EuclideanSpace ℝ (Fin n))))] fun x => max ({x : EuclideanSpace ℝ (Fin n) | 0 < x
        j}.indicator (Section2.boundary_trace n hn (⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure
        ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D hΩ_bounded
        hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.1 (section2_phase_geometry n Ω D
        hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.2 ⟨w.val.fst,
        w.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) x - 0) 0) :
    (Section2.boundary_trace n hn (⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set
        (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (section2_phase_geometry n Ω D hΩ_bounded
        hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.1 (section2_phase_geometry n Ω D
        hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap).1.2 ⟨ψ.val.fst,
        ψ.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1)
        : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set
        (EuclideanSpace ℝ (Fin n))))] (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := (⟨(Ω : Set
      (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := (D 0 ⊔ D 1 : TopologicalSpace.Opens
      (EuclideanSpace ℝ (Fin n)))
  let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  let g := (section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
      hgap)
  let Tplus := Section2.boundary_trace n hn U g.1.1 g.1.2
  let Tminus := Section2.boundary_trace n hn V g.2.1 g.2.2
  let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
  let vp : ↥(Sobolev.h1_subspace U) := ⟨v.val.fst, v.property.1⟩
  let vm : ↥(Sobolev.h1_subspace V) := ⟨v.val.snd, v.property.2⟩
  let wp : ↥(Sobolev.h1_subspace U) := ⟨w.val.fst, w.property.1⟩
  let wm : ↥(Sobolev.h1_subspace V) := ⟨w.val.snd, w.property.2⟩
  let ψp : ↥(Sobolev.h1_subspace U) := ⟨ψ.val.fst, ψ.property.1⟩
  let ψm : ↥(Sobolev.h1_subspace V) := ⟨ψ.val.snd, ψ.property.2⟩
  have htrans := section2_trace_ae_transfer n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap
  exact section7_linear_outer_zero _ ((htrans _ _).1 hψ3).1 ((htrans _ _).1 hw3).1 ((htrans _ _).1
      hv3).1
    hu.1 hφ

end PaperFormalization.Internal

end
