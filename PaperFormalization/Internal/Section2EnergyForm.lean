module

public import PaperFormalization.Internal.Section2EnergyFormZeroTrace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose

/-! # The concrete continuous Section 2 energy bilinear form -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped BigOperators
open PaperFormalization.Section2

namespace PaperFormalization.Internal

/-- The displayed energy pairing is continuous, symmetric, and nonnegative. -/
theorem section2_exists_energy_form_of_frontier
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
    (hDU : ∀ i, frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      frontier ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)))
    (hDV : ∀ i, frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      frontier ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) :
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
    ∃ B : P →L[ℝ] P →L[ℝ] ℝ,
      (∀ u v, B u v = B v u) ∧ (∀ u, 0 ≤ B u u) ∧ ∀ u v, B u v =
        (∫ x, inner ℝ (u.val.fst.snd x) (v.val.fst.snd x) ∂volume.restrict (U : Set _)) +
        (∑ i : Fin 2, ∫ x, k i * inner ℝ (u.val.snd.snd x) (v.val.snd.snd x)
          ∂volume.restrict ((D i) : Set _)) +
        ∑ i : Fin 2, γ⁻¹ * ∫ x,
          (Tplus ⟨u.val.fst, u.property.1⟩ x - Tminus ⟨u.val.snd, u.property.2⟩ x) *
          (Tplus ⟨v.val.fst, v.property.1⟩ x - Tminus ⟨v.val.snd, v.property.2⟩ x) ∂σ (D i) := by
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
  let C := Section2EnergyForm.minus Ω D
  let G := (Section2EnergyForm.gradient U).comp A
  let H := (Section2EnergyForm.gradient V).comp C
  have hDi (i : Fin 2) : (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
    fin_cases i <;> simp
  have hR (i : Fin 2) := exists_lp_restriction_clm
    (E := EuclideanSpace ℝ (Fin n)) (Measure.restrict_mono (hDi i) le_rfl (μ := volume))
  choose R hRn hRae using hR
  have hJ (i : Fin 2) := Section2EnergyForm.exists_jump_clm
    (show σ (D i) ≤ σ U from Measure.restrict_mono (hDU i) le_rfl)
    (show σ (D i) ≤ σ V from Measure.restrict_mono (hDV i) le_rfl)
    (Tplus.comp A) (Tminus.comp C)
  choose J hJae using hJ
  let Q := fun i : Fin 2 => (R i).comp H
  let B := Section2EnergyForm.weightedForm G Q J γ k
  exact ⟨B,
    Section2EnergyForm.weightedForm_symm G Q J γ k,
    Section2EnergyForm.weightedForm_nonneg G Q J γ k hγ hk,
    fun u v => Section2EnergyForm.weightedForm_eq_integral G Q J γ k
      (fun (z : P) x => z.val.fst.snd x) (fun (z : P) x => z.val.snd.snd x)
      (fun _ (z : P) x => Tplus (A z) x - Tminus (C z) x)
      (fun _ => Filter.EventuallyEq.rfl) (fun i z => hRae i (H z)) hJae u v⟩

/-- The diagonal is exactly the literal quadratic energy body. -/
theorem section2_energy_form_diag_of_frontier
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
    (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i) :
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
    ∀ (B : P →L[ℝ] P →L[ℝ] ℝ),
      (∀ u v, B u v =
        (∫ x, inner ℝ (u.val.fst.snd x) (v.val.fst.snd x) ∂volume.restrict (U : Set _)) +
        (∑ i : Fin 2, ∫ x, k i * inner ℝ (u.val.snd.snd x) (v.val.snd.snd x)
          ∂volume.restrict ((D i) : Set _)) +
        ∑ i : Fin 2, γ⁻¹ * ∫ x,
          (Tplus ⟨u.val.fst, u.property.1⟩ x - Tminus ⟨u.val.snd, u.property.2⟩ x) *
          (Tplus ⟨v.val.fst, v.property.1⟩ x - Tminus ⟨v.val.snd, v.property.2⟩ x) ∂σ (D i)) → ∀ u, B u u =
      (∫ x, ‖u.val.fst.snd x‖ ^ 2 ∂volume.restrict (U : Set _)) +
      (∑ i : Fin 2, ∫ x, k i * ‖u.val.snd.snd x‖ ^ 2 ∂volume.restrict ((D i) : Set _)) +
      ∑ i : Fin 2, γ⁻¹ * ∫ x,
        |Tplus ⟨u.val.fst, u.property.1⟩ x - Tminus ⟨u.val.snd, u.property.2⟩ x| ^ 2 ∂σ (D i) := by
  dsimp only
  intro B hB u
  exact (hB u u).trans (Section2EnergyForm.diagonal_integrals _ _ _ _ _ _ γ k)

end PaperFormalization.Internal

end
