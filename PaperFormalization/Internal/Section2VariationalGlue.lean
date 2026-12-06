module

import PaperFormalization.Internal.Section2EnergyForm
import PaperFormalization.Internal.Section2EnergyFormZeroTrace
import PaperFormalization.Internal.Section2PhaseFacts
import PaperFormalization.Internal.Section2PhaseBoundary
public import PaperFormalization.Frozen.Section2Admissible
public import PaperFormalization.Frozen.Section2Energy
public import PaperFormalization.Frozen.Section2HhalfBoundary
public import PaperFormalization.Internal.Section2VariationalGlueAffine

/-! # Section 2 variational form and admissible affine set -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped BigOperators
open PaperFormalization.Section2

namespace PaperFormalization.Internal

theorem section2_exists_energy_form :
∀ (n : ℕ) (hn : 2 ≤ n)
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
  (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i),
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩;
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1;
  let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))));
  let g := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap;
  let Tplus := Section2.boundary_trace n hn U g.1.1 g.1.2;
  let Tminus := Section2.boundary_trace n hn V g.2.1 g.2.2;
  let P := Sobolev.piecewise_h1_subspace Ω (D 0) (D 1);
  let _A := Section2.admissible n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap;
  let I := Section2.energy n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk;
  ∃ B : P →L[ℝ] P →L[ℝ] ℝ,
    (∀ u v, B u v = B v u) ∧ (∀ u, 0 ≤ B u u) ∧
    (∀ u v, B u v =
      (∫ x, inner ℝ (u.val.fst.snd x) (v.val.fst.snd x) ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) +
      (∑ i : Fin 2, ∫ x, k i * inner ℝ (u.val.snd.snd x) (v.val.snd.snd x)
        ∂volume.restrict ((D i) : Set (EuclideanSpace ℝ (Fin n)))) +
      ∑ i : Fin 2, γ⁻¹ * ∫ x,
        (Tplus ⟨u.val.fst, u.property.1⟩ x - Tminus ⟨u.val.snd, u.property.2⟩ x) *
        (Tplus ⟨v.val.fst, v.property.1⟩ x - Tminus ⟨v.val.snd, v.property.2⟩ x) ∂σ (D i)) ∧
    ∀ u, B u u = I u := by
  intro n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk
    U V σ g Tplus Tminus P A I
  have hDU := section2_frontier_inclusion_subset_outer n Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap
  have hDV := section2_frontier_inclusion_subset_union n Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap
  exact (section2_exists_energy_form_of_frontier n hn Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap γ hγ k hk hDU hDV).elim fun B hB =>
      ⟨B, hB.1, hB.2.1, hB.2.2,
        section2_energy_form_diag_of_frontier n hn Ω D hΩ_bounded hΩ_lipschitz
          hD_lipschitz hD_inside hclearance hgap γ hγ k hk B hB.2.2⟩


theorem section2_exists_zero_trace_closed_submodule :
∀ (n : ℕ) (hn : 2 ≤ n)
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
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y),
  let _E := EuclideanSpace ℝ (Fin n);
  let P := Sobolev.piecewise_h1_subspace Ω (D 0) (D 1);
  let σ := Measure.restrict (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))) (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))));
  let A := Section2.admissible n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap;
  ∃ Z : ClosedSubmodule ℝ P, (Z : Set P) = A (0 : Lp ℝ 2 σ) := by
  intro n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap _E P σ A

  have hΩU := section2_frontier_outer_subset n Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap
  exact (section2_exists_zero_outer_trace_subspace_of_frontier n hn Ω D hΩ_bounded
    hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap hΩU).elim
      fun Z hZ =>
        ⟨Z, Set.ext fun z => (hZ z).trans
          (Section2VariationalGlue.ae_zero_iff_lp_zero σ _)⟩


theorem section2_exists_admissible_of_mem_hhalf_boundary :
∀ (n : ℕ) (hn : 2 ≤ n)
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
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y),
  let _E := EuclideanSpace ℝ (Fin n);
  let P := Sobolev.piecewise_h1_subspace Ω (D 0) (D 1);
  let σ := Measure.restrict (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))) (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))));
  let A := Section2.admissible n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap;
  ∀ φ : Lp ℝ 2 σ, Section2.mem_hhalf_boundary n hn Ω hΩ_bounded hΩ_lipschitz φ → ∃ l : P, l ∈ A φ := by
  intro n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap _E P σ A φ hφ
  dsimp only [Section2.mem_hhalf_boundary] at hφ
  change (∃ w : ↥(Sobolev.h1_subspace Ω),
    Section2.boundary_trace n hn Ω hΩ_bounded hΩ_lipschitz w = φ) at hφ
  exact hφ.elim fun w hw =>
    (section2_exists_outer_extension n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap w).elim fun l hl =>
        ⟨l, hl.trans ((Lp.ext_iff).mp hw)⟩

end PaperFormalization.Internal

end
