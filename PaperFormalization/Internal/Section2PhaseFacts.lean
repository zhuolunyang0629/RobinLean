module

public import PaperFormalization.Internal.Section2PhaseBoundary
public import PaperFormalization.Internal.Section2Integrability
public import PaperFormalization.Internal.Section2OuterExtension
public import PaperFormalization.Internal.Section2Rigidity

/-! # Unconditional Section 2 phase facts

The conditional helpers `*_of_frontier` take the canonical frontier facts as hypotheses; this module
discharges them from `Internal.Section2PhaseBoundary`. Statements are those of the conditional
helpers with the frontier hypotheses removed. -/

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Section2
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

theorem section2_integrable_terms
    (n : ℕ)
    (hn : 2 ≤ n)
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
    (k : Fin 2 → ℝ)
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))) :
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
    let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
    let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
    ∀ (v : ↥(Sobolev.h1_subspace U)) (w : ↥(Sobolev.h1_subspace V)) (i : Fin 2),
    Integrable (fun x => ‖u.val.fst.snd x‖ ^ 2) (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) ∧
    Integrable (fun x => k i * ‖u.val.snd.snd x‖ ^ 2) (volume.restrict ((D i) : Set (EuclideanSpace ℝ (Fin n)))) ∧
    Integrable (fun x => |Tplus up x - Tminus um x| ^ 2) (σ (D i)) ∧
    Integrable (fun x => inner ℝ (u.val.fst.snd x) (v.val.snd x)) (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) ∧
    Integrable (fun x => (Tplus up x - Tminus um x) * Tplus v x) (σ (D i)) ∧
    Integrable (fun x => k i * inner ℝ (u.val.snd.snd x) (w.val.snd x))
      (volume.restrict ((D i) : Set (EuclideanSpace ℝ (Fin n)))) ∧
    Integrable (fun x => (Tplus up x - Tminus um x) * Tminus w x) (σ (D i)) := by
  exact section2_integrable_terms_of_frontier n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap k (section2_frontier_inclusion_subset_outer n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap) (section2_frontier_inclusion_subset_union n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap) u

theorem section2_trace_ae_transfer
    (n : ℕ)
    (hn : 2 ≤ n)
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
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y) :
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩
    let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
    let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      (f =ᵐ[σ U] g → f =ᵐ[σ Ω] g ∧ ∀ i, f =ᵐ[σ (D i)] g) ∧
      (f =ᵐ[σ V] g → ∀ i, f =ᵐ[σ (D i)] g) := by
  exact section2_trace_ae_transfer_of_frontier n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap (section2_frontier_outer_subset n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap) (section2_frontier_inclusion_subset_outer n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap) (section2_frontier_inclusion_subset_union n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap)

theorem section2_exists_outer_extension
    (n : ℕ)
    (hn : 2 ≤ n)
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
  exact section2_exists_outer_extension_of_frontier n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap (section2_frontier_outer_subset n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap) w

theorem section2_piecewise_rigidity
    (n : ℕ)
    (hn : 2 ≤ n)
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
    (hΩ_domain : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hD_domain : ∀ i, IsConnected (D i : Set (EuclideanSpace ℝ (Fin n))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))) :
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  let g := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
  let Tplus := boundary_trace n hn U g.1.1 g.1.2
  let Tminus := boundary_trace n hn V g.2.1 g.2.2
  let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
  (u.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (U : Set _)] 0 →
  (u.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (V : Set _)] 0 →
  (∀ i, (Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ (D i)] (Tminus um : EuclideanSpace ℝ (Fin n) → ℝ)) →
  (Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω] 0 →
  (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (U : Set _)] 0 ∧
    (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (V : Set _)] 0 := by
  exact section2_piecewise_rigidity_of_frontier n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap hΩ_domain hD_domain (section2_frontier_outer_subset n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap) (section2_frontier_inclusion_subset_outer n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap) (section2_frontier_inclusion_subset_union n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap) (section2_frontier_union_subset n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap) u

end PaperFormalization.Internal

end
