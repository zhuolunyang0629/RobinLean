module

public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Internal.Section2PhaseGeometry
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FinCases

/-! # Integrability of the displayed Section 2 terms -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open PaperFormalization.Section2

namespace PaperFormalization.Internal

theorem section2_integrable_terms_of_frontier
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
    (k : Fin 2 → ℝ)
    (hDU : ∀ i, frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      frontier ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)))
    (hDV : ∀ i, frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      frontier ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))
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
  dsimp only
  intro v w i
  have hDiUnion : (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
    fin_cases i <;> simp
  have hgradUnion : MemLp (fun x => u.val.snd.snd x) 2
      (volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) := by
    exact Lp.memLp _
  have hgradDi : MemLp (fun x => u.val.snd.snd x) 2
      (volume.restrict ((D i : Set (EuclideanSpace ℝ (Fin n))))) :=
    MemLp.mono_measure (Measure.restrict_mono hDiUnion le_rfl) hgradUnion
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  let g := PaperFormalization.Internal.section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
  let Tplus := boundary_trace n hn U g.1.1 g.1.2
  let Tminus := boundary_trace n hn V g.2.1 g.2.2
  let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
  have hbulkU : Integrable (fun x => ‖u.val.fst.snd x‖ ^ 2)
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) := by
    exact (memLp_two_iff_integrable_sq_norm (Lp.memLp u.val.fst.snd).aestronglyMeasurable).mp
      (Lp.memLp u.val.fst.snd)
  have hbulkDi : Integrable (fun x => ‖u.val.snd.snd x‖ ^ 2)
      (volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))) := by
    exact (memLp_two_iff_integrable_sq_norm hgradDi.aestronglyMeasurable).mp hgradDi
  have hbulkDiK : Integrable (fun x => k i * ‖u.val.snd.snd x‖ ^ 2)
      (volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))) := by
    exact hbulkDi.const_mul (k i)
  have hμDU : σ (D i) ≤ σ U := by
    change (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) ≤
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (U : Set (EuclideanSpace ℝ (Fin n))))
    exact Measure.restrict_mono (hDU i) le_rfl
  have hDVset : frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      frontier (V : Set (EuclideanSpace ℝ (Fin n))) := by
    simpa [V] using hDV i
  have hμDV : σ (D i) ≤ σ V := by
    change (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) ≤
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (V : Set (EuclideanSpace ℝ (Fin n))))
    exact Measure.restrict_mono hDVset le_rfl
  have hplusU : MemLp (fun x => Tplus up x) 2 (σ U) := Lp.memLp (Tplus up)
  have hminusV : MemLp (fun x => Tminus um x) 2 (σ V) := Lp.memLp (Tminus um)
  have hplusDi : MemLp (fun x => Tplus up x) 2 (σ (D i)) := MemLp.mono_measure hμDU hplusU
  have hminusDi : MemLp (fun x => Tminus um x) 2 (σ (D i)) := MemLp.mono_measure hμDV hminusV
  have hresDi : MemLp (fun x => Tplus up x - Tminus um x) 2 (σ (D i)) := hplusDi.sub hminusDi
  have htraceSq : Integrable (fun x => |Tplus up x - Tminus um x| ^ 2) (σ (D i)) := by
    simpa only [Real.norm_eq_abs] using
      (memLp_two_iff_integrable_sq_norm hresDi.aestronglyMeasurable).mp hresDi
  have hTplusV : MemLp (fun x => Tplus v x) 2 (σ (D i)) :=
    MemLp.mono_measure hμDU (Lp.memLp (Tplus v))
  have hTminusW : MemLp (fun x => Tminus w x) 2 (σ (D i)) :=
    MemLp.mono_measure hμDV (Lp.memLp (Tminus w))
  have hplusPair : Integrable (fun x => (Tplus up x - Tminus um x) * Tplus v x) (σ (D i)) :=
    hresDi.integrable_mul hTplusV
  have hminusPair : Integrable (fun x => (Tplus up x - Tminus um x) * Tminus w x) (σ (D i)) :=
    hresDi.integrable_mul hTminusW
  have hvolumePairU : Integrable (fun x => inner ℝ (u.val.fst.snd x) (v.val.snd x))
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) :=
    L2.integrable_inner u.val.fst.snd v.val.snd
  have hvolumePairDi : Integrable (fun x => inner ℝ (u.val.snd.snd x) (w.val.snd x))
      (volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))) := by
    have hpairUnion : Integrable (fun x => inner ℝ (u.val.snd.snd x) (w.val.snd x))
        (volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) :=
      L2.integrable_inner u.val.snd.snd w.val.snd
    exact hpairUnion.mono_measure (Measure.restrict_mono hDiUnion le_rfl)
  have hvolumePairDiK : Integrable (fun x => k i * inner ℝ (u.val.snd.snd x) (w.val.snd x))
      (volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))) := by
    exact hvolumePairDi.const_mul (k i)
  exact ⟨hbulkU, hbulkDiK, htraceSq, hvolumePairU, hplusPair, hvolumePairDiK, hminusPair⟩

 theorem section2_trace_ae_transfer_of_frontier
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
    (hΩU : frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆
      frontier ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)))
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
    ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      (f =ᵐ[σ U] g → f =ᵐ[σ Ω] g ∧ ∀ i, f =ᵐ[σ (D i)] g) ∧
      (f =ᵐ[σ V] g → ∀ i, f =ᵐ[σ (D i)] g) := by
  dsimp only
  intro f g
  constructor
  · intro h
    constructor
    · exact h.filter_mono (ae_mono (Measure.restrict_mono hΩU le_rfl))
    · intro i
      exact h.filter_mono (ae_mono (Measure.restrict_mono (hDU i) le_rfl))
  · intro h i
    have hDVset : frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
        frontier ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := hDV i
    exact h.filter_mono (ae_mono (Measure.restrict_mono hDVset le_rfl))

end PaperFormalization.Internal

end
