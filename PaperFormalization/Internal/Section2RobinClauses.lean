module

public import PaperFormalization.Internal.Section2RobinClausesTests
public import PaperFormalization.Frozen.Section2Energy
public import PaperFormalization.Frozen.Section2Admissible

/-! # Variational minimizers and the literal weak Robin clauses -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped BigOperators

namespace PaperFormalization.Internal

theorem section2_minimizer_iff_robin_clauses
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
  (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
  (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
  (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))) :
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩;
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1;
  let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))));
  let g := Internal.section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap;
  let Tplus := Section2.boundary_trace n hn U g.1.1 g.1.2;
  let Tminus := Section2.boundary_trace n hn V g.2.1 g.2.2;
  let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩;
  let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩;
  let A := Section2.admissible n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap;
  let I := Section2.energy n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk;
  (u ∈ A φ ∧ ∀ v ∈ A φ, I u ≤ I v) ↔
    (((Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω] φ) ∧
    (∀ v : ↥(Sobolev.h1_subspace U),
      (Tplus v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω] (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) →
      (∫ x, inner ℝ (u.val.fst.snd x) (v.val.snd x) ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) +
        (∑ i : Fin 2, γ⁻¹ *
          ∫ x, (Tplus up x - Tminus um x) * Tplus v x ∂σ (D i)) = 0) ∧
    ∀ w : ↥(Sobolev.h1_subspace V),
      (∑ i : Fin 2,
        ∫ x, k i * inner ℝ (u.val.snd.snd x) (w.val.snd x) ∂volume.restrict ((D i) : Set (EuclideanSpace ℝ (Fin n)))) -
        (∑ i : Fin 2, γ⁻¹ *
          ∫ x, (Tplus up x - Tminus um x) * Tminus w x ∂σ (D i)) = 0) := by
  intro U V σ g Tplus Tminus up um A I
  let P := ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))
  have hΩU := section2_frontier_outer_subset n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap
  have hDU := section2_frontier_inclusion_subset_outer n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap
  have hDV := section2_frontier_inclusion_subset_union n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap
  exact (section2_exists_energy_form_of_frontier n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap γ hγ k hk hDU hDV).elim fun B hb => by
    have hdiag : ∀ z : P, B z z = I z :=
      section2_energy_form_diag_of_frontier n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
        hD_inside hclearance hgap γ hγ k hk B hb.2.2
    let p := fun v : ↥(Sobolev.h1_subspace U) =>
      (∫ x, inner ℝ (u.val.fst.snd x) (v.val.snd x) ∂volume.restrict (U : Set _)) +
        ∑ i : Fin 2, γ⁻¹ * ∫ x, (Tplus up x - Tminus um x) * Tplus v x ∂σ (D i)
    let m := fun w : ↥(Sobolev.h1_subspace V) =>
      (∑ i : Fin 2, ∫ x, k i * inner ℝ (u.val.snd.snd x) (w.val.snd x)
        ∂volume.restrict (D i : Set _)) -
        ∑ i : Fin 2, γ⁻¹ * ∫ x, (Tplus up x - Tminus um x) * Tminus w x ∂σ (D i)
    have ht : (∀ v, B u (Section2RobinClauses.pair Ω D v 0) = p v) ∧
        (∀ w, B u (Section2RobinClauses.pair Ω D 0 w) = m w) :=
      Section2RobinClauses.phase_tests Ω D γ k Tplus Tminus
        (fun i => Measure.restrict_mono (hDU i) le_rfl)
        (fun i => Measure.restrict_mono (hDV i) le_rfl) B hb.2.2 u
    exact (exists_lp_restriction_clm (E := ℝ)
      (show σ Ω ≤ σ U from Measure.restrict_mono hΩU le_rfl)).elim fun R hR => by
      have hmin : (u ∈ A φ ∧ ∀ v ∈ A φ, I u ≤ I v) ↔
          (u ∈ A φ ∧ ∀ z : P,
            (Tplus ⟨z.val.fst, z.property.1⟩ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω] 0 →
            B u z = 0) :=
        Section2RobinClauses.fiber_iff B hb.1 hb.2.1 I hdiag
          (Tplus.comp (Section2EnergyForm.plus Ω D)) R hR.2 φ (A φ) (fun _ => Iff.rfl) u
      change (u ∈ A φ ∧ ∀ v ∈ A φ, I u ≤ I v) ↔
        (u ∈ A φ ∧
          (∀ v : ↥(Sobolev.h1_subspace U),
            (Tplus v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω] 0 → p v = 0) ∧
          ∀ w : ↥(Sobolev.h1_subspace V), m w = 0)
      clear_value p m A I Tplus Tminus g
      refine hmin.trans ?_
      have hzero : (Tplus 0 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω] 0 := by
        rw [map_zero]
        exact (Lp.coeFn_zero ℝ 2 (σ U)).filter_mono
          (ae_mono (Measure.restrict_mono hΩU le_rfl))
      have hsplit := Section2RobinClauses.split_tests B u (Section2RobinClauses.pair Ω D)
        (fun z : P => (⟨z.val.fst, z.property.1⟩ : ↥(Sobolev.h1_subspace U)))
        (fun z : P => (⟨z.val.snd, z.property.2⟩ : ↥(Sobolev.h1_subspace V)))
        (fun v => (Tplus v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω] 0)
        hzero (fun _ _ => rfl) (Section2RobinClauses.pair_decompose Ω D) p m ht
      exact and_congr_right (fun _ => hsplit)

end PaperFormalization.Internal

end
