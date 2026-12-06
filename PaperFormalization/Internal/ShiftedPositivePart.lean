module

public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Internal.Section2PhaseGeometry
import PaperFormalization.Internal.ShiftedPositivePartHelper

/-! # Shifted positive parts on the Section 2 phases -/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization.Sobolev
open scoped ContDiff

namespace PaperFormalization.Internal

/-- An H¹ function remains in the domain after its scalar part is shifted and
truncated; the weak gradient and boundary trace have the corresponding formulas. -/
theorem exists_h1_shifted_positive_part
    {n : ℕ} (hn : 2 ≤ n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hW_bounded : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hW_lipschitz : Geometry.has_lipschitz_boundary W)
    (u : ↥(Sobolev.h1_subspace W)) (M : ℝ) :
    ∃ w : ↥(Sobolev.h1_subspace W),
      (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        (fun x ↦ max ((u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x - M) 0) ∧
      (w.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        (fun x ↦ if M < (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x then
          (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x else 0) ∧
      ((PaperFormalization.Section2.boundary_trace n hn W hW_bounded hW_lipschitz w :
        EuclideanSpace ℝ (Fin n) → ℝ)) =ᵐ[
          (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (frontier (W : Set (EuclideanSpace ℝ (Fin n))))]
        (fun x ↦ max
          (((PaperFormalization.Section2.boundary_trace n hn W hW_bounded hW_lipschitz u :
            EuclideanSpace ℝ (Fin n) → ℝ) x) - M) 0) := by
  classical
  have hbase := ShiftedPositivePart.exists_h1_shifted_positive_part_base hW_bounded u M
  let w := Classical.choose hbase
  have hw := Classical.choose_spec hbase
  have htrace := ShiftedPositivePart.boundary_trace_shifted_positive_part
    hn hW_bounded hW_lipschitz u w M hw.1
  exact ⟨w, hw.1, hw.2, htrace⟩

/-- Construct the shifted positive part independently on the exterior and
inclusion-union phases, with the corresponding trace formulas. -/
theorem exists_piecewise_shifted_positive_part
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
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))) (M : ℝ) :
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩
    let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
    let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    let g := Internal.section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap
    let Tplus := PaperFormalization.Section2.boundary_trace n hn U g.1.1 g.1.2
    let Tminus := PaperFormalization.Section2.boundary_trace n hn V g.2.1 g.2.2
    let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
    let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
    ∃ w : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)),
      (w.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
        (fun x ↦ max ((u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) x - M) 0) ∧
      (w.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
        (fun x ↦ if M < (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) x then
          (u.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x else 0) ∧
      ((Tplus (⟨w.val.fst, w.property.1⟩ : ↥(Sobolev.h1_subspace U)) :
        EuclideanSpace ℝ (Fin n) → ℝ)) =ᵐ[σ U]
        (fun x ↦ max ((Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) x - M) 0) ∧
      (w.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
        (fun x ↦ max ((u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) x - M) 0) ∧
      (w.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
        (fun x ↦ if M < (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) x then
          (u.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x else 0) ∧
      ((Tminus (⟨w.val.snd, w.property.2⟩ : ↥(Sobolev.h1_subspace V)) :
        EuclideanSpace ℝ (Fin n) → ℝ)) =ᵐ[σ V]
        (fun x ↦ max ((Tminus um : EuclideanSpace ℝ (Fin n) → ℝ) x - M) 0) := by
  classical
  dsimp only
  let g := Internal.section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let Tplus := PaperFormalization.Section2.boundary_trace n hn U g.1.1 g.1.2
  let Tminus := PaperFormalization.Section2.boundary_trace n hn V g.2.1 g.2.2
  let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
  have hplus := exists_h1_shifted_positive_part hn g.1.1 g.1.2 up M
  let wp := Classical.choose hplus
  have hwplus := Classical.choose_spec hplus
  have hps := hwplus.1
  have hpg := hwplus.2.1
  have hpt := hwplus.2.2
  have hminus := exists_h1_shifted_positive_part hn g.2.1 g.2.2 um M
  let wm := Classical.choose hminus
  have hwminus := Classical.choose_spec hminus
  have hms := hwminus.1
  have hmg := hwminus.2.1
  have hmt := hwminus.2.2
  let w : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)) :=
    ⟨WithLp.toLp 2 (wp.val, wm.val), by
      change wp.val ∈ (Sobolev.h1_subspace U) ∧ wm.val ∈ (Sobolev.h1_subspace V)
      exact ⟨wp.property, wm.property⟩⟩
  refine ⟨w, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [w, WithLp.toLp_fst] using hps
  · simpa only [w, WithLp.toLp_fst] using hpg
  · simpa only [w, WithLp.toLp_fst] using hpt
  · simpa only [w, WithLp.toLp_snd] using hms
  · simpa only [w, WithLp.toLp_snd] using hmg
  · simpa only [w, WithLp.toLp_snd] using hmt

/-- The shifted positive-part difference has the sign and size needed for a
maximum-principle test. -/
theorem shifted_pos_part_jump_ineq (a b M : ℝ) :
    (max (a - M) 0 - max (b - M) 0) ^ 2 ≤
      (a - b) * (max (a - M) 0 - max (b - M) 0) := by
  by_cases ha : M < a <;> by_cases hb : M < b
  · simp only [max_eq_left (le_of_lt (sub_pos.mpr ha)), max_eq_left (le_of_lt (sub_pos.mpr hb))]
    nlinarith
  · simp only [max_eq_left (le_of_lt (sub_pos.mpr ha)), max_eq_right (sub_nonpos.mpr (le_of_not_gt hb))]
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt hb)) (sub_nonneg.mpr (le_of_lt ha))]
  · simp only [max_eq_right (sub_nonpos.mpr (le_of_not_gt ha)), max_eq_left (le_of_lt (sub_pos.mpr hb))]
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt ha)) (sub_nonneg.mpr (le_of_lt hb))]
  · simp [max_eq_right (sub_nonpos.mpr (le_of_not_gt ha)), max_eq_right (sub_nonpos.mpr (le_of_not_gt hb))]

/-- A value at or below the shift has zero positive part. -/
theorem shifted_pos_part_le_zero_of_le {a M : ℝ} (h : a ≤ M) : max (a - M) 0 = 0 := by
  exact max_eq_right (sub_nonpos.mpr h)

end PaperFormalization.Internal

end
