module

public import PaperFormalization.Frozen.Section2Admissible
import PaperFormalization.Internal.Section2EnergyFormMaps
import PaperFormalization.Internal.Section2PhaseBoundary

/-! # Translation of the admissible trace constraint -/

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Section2

namespace PaperFormalization.Internal

namespace Section2VariationalGlue

/-- The zero L² representative is almost everywhere the zero function. -/
theorem ae_zero_iff_lp_zero
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    (f =ᵐ[μ] (0 : α → ℝ)) ↔ (f =ᵐ[μ] (0 : Lp ℝ 2 μ)) :=
  ⟨fun h => h.trans (Lp.coeFn_zero ℝ 2 μ).symm,
    fun h => h.trans (Lp.coeFn_zero ℝ 2 μ)⟩

/-- Translate an affine trace fiber by any one of its elements. -/
theorem trace_fiber_sub
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ ν : Measure α} (hμν : μ ≤ ν) (T : X →L[ℝ] Lp ℝ 2 ν)
    (φ : Lp ℝ 2 μ) (l u : X)
    (hl : (T l : α → ℝ) =ᵐ[μ] φ) :
    ((T u : α → ℝ) =ᵐ[μ] φ) ↔
      ((T (u - l) : α → ℝ) =ᵐ[μ] (0 : Lp ℝ 2 μ)) := by
  have hsub : (T (u - l) : α → ℝ) =ᵐ[μ] fun x => T u x - T l x := by
    rw [map_sub]
    exact (Lp.coeFn_sub (T u) (T l)).filter_mono (ae_mono hμν)
  have hz : (0 : Lp ℝ 2 μ) =ᵐ[μ] (0 : α → ℝ) := Lp.coeFn_zero ℝ 2 μ
  constructor
  · intro hu
    have hd : (fun x => T u x - T l x) =ᵐ[μ] (0 : α → ℝ) := by
      filter_upwards [hu, hl] with x hu hl
      exact sub_eq_zero.mpr (hu.trans hl.symm)
    exact (hsub.trans hd).trans hz.symm
  · intro hu
    have hd := hsub.symm.trans (hu.trans hz)
    filter_upwards [hd, hl] with x hd hl
    exact (sub_eq_zero.mp hd).trans hl

end Section2VariationalGlue

theorem section2_mem_admissible_iff_sub_mem_zero :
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
  ∀ φ : Lp ℝ 2 σ, ∀ l : P, l ∈ A φ → ∀ u : P, u ∈ A φ ↔ (u - l) ∈ A (0 : Lp ℝ 2 σ) := by
  intro n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap _E P σ A φ l hl u
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
  let g := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap
  let Tplus := Section2.boundary_trace n hn U g.1.1 g.1.2
  have hΩU := section2_frontier_outer_subset n Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap
  exact Section2VariationalGlue.trace_fiber_sub
    (Measure.restrict_mono hΩU le_rfl)
    (Tplus.comp (Section2EnergyForm.plus Ω D)) φ l u hl

end PaperFormalization.Internal

end
