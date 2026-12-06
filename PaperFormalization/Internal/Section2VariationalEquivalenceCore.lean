module

public import Mathlib.Topology.Connected.Basic
public import PaperFormalization.Frozen.Section2HhalfBoundary
public import PaperFormalization.Frozen.Section2Energy
public import PaperFormalization.Frozen.Section2Admissible
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Internal.Section2RobinClauses
public import PaperFormalization.Internal.Section2VariationalGlue

/-! # Variational equivalence from the energy minimizer -/

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Section2

namespace PaperFormalization.Internal

theorem section2_variational_equivalence_of_r21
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
    (hΩ_domain : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hD_domain : ∀ i, IsConnected (D i : Set (EuclideanSpace ℝ (Fin n))))
    (γ : ℝ) (hγ : 0 < γ)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (hφ : mem_hhalf_boundary n hn Ω hΩ_bounded hΩ_lipschitz φ)
    (hR21 : ∀ (n : ℕ) (hn : 2 ≤ n)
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
      let E := EuclideanSpace ℝ (Fin n);
      let P := Sobolev.piecewise_h1_subspace Ω (D 0) (D 1);
      let σ := Measure.restrict (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n)))
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))));
      let A := Section2.admissible n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
        hD_inside hclearance hgap;
      let I := Section2.energy n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
        hD_inside hclearance hgap γ hγ k hk;
      IsConnected (Ω : Set E) → (∀ i, IsConnected (D i : Set E)) →
      ∀ φ : Lp ℝ 2 σ,
        Section2.mem_hhalf_boundary n hn Ω hΩ_bounded hΩ_lipschitz φ →
        ∃! u : P, u ∈ A φ ∧ ∀ v : P, v ∈ A φ → I u ≤ I v) :
    (∀ u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)),
      (u ∈ admissible n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap φ ∧
        ∀ v ∈ admissible n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap φ,
          energy n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk u ≤
            energy n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk v) ↔
        is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk φ u) ∧
    ∃! u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)),
      is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk φ u := by
  let P := ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))
  let A := Section2.admissible n hn Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap
  let I := Section2.energy n hn Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap γ hγ k hk
  have hiff : ∀ u : P, (u ∈ A φ ∧ ∀ v ∈ A φ, I u ≤ I v) ↔
      PaperFormalization.Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz
        hD_lipschitz hD_inside hclearance hgap γ hγ k hk φ u := by
    intro u
    exact (section2_minimizer_iff_robin_clauses n hn Ω D hΩ_bounded hΩ_lipschitz
      hD_lipschitz hD_inside hclearance hgap γ hγ k hk φ u).trans Iff.rfl.symm
  have hmin : ∃! u : P, u ∈ A φ ∧ ∀ v : P, v ∈ A φ → I u ≤ I v :=
    hR21 n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
      γ hγ k hk hΩ_domain hD_domain φ hφ
  refine ⟨hiff, ?_⟩
  exact hmin.elim fun u hu huniq =>
    ⟨u, (hiff u).mp hu, fun v hv => huniq v ((hiff v).mpr hv)⟩

end PaperFormalization.Internal

end
