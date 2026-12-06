module

public import PaperFormalization.Internal.Section2RobinClausesQuadratic
public import PaperFormalization.Internal.Section2PhaseBoundary
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Independent exterior and interior tests for the energy form -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped BigOperators
open PaperFormalization.Section2

namespace PaperFormalization.Internal
namespace Section2RobinClauses

theorem phase_tests
    {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (γ : ℝ) (k : Fin 2 → ℝ) :
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩
    let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
    let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    ∀ (Tplus : ↥(Sobolev.h1_subspace U) →L[ℝ] Lp ℝ 2 (σ U))
      (Tminus : ↥(Sobolev.h1_subspace V) →L[ℝ] Lp ℝ 2 (σ V)),
      (∀ i, σ (D i) ≤ σ U) → (∀ i, σ (D i) ≤ σ V) →
    let P := ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))
    ∀ (B : P →L[ℝ] P →L[ℝ] ℝ),
      (∀ u v, B u v =
        (∫ x, inner ℝ (u.val.fst.snd x) (v.val.fst.snd x) ∂volume.restrict (U : Set _)) +
        (∑ i : Fin 2, ∫ x, k i * inner ℝ (u.val.snd.snd x) (v.val.snd.snd x)
          ∂volume.restrict ((D i) : Set _)) +
        ∑ i : Fin 2, γ⁻¹ * ∫ x,
          (Tplus ⟨u.val.fst, u.property.1⟩ x - Tminus ⟨u.val.snd, u.property.2⟩ x) *
          (Tplus ⟨v.val.fst, v.property.1⟩ x - Tminus ⟨v.val.snd, v.property.2⟩ x) ∂σ (D i)) → ∀ u : P,
      (∀ v : ↥(Sobolev.h1_subspace U), B u (pair Ω D v 0) =
        (∫ x, inner ℝ (u.val.fst.snd x) (v.val.snd x) ∂volume.restrict (U : Set _)) +
        ∑ i : Fin 2, γ⁻¹ * ∫ x,
          (Tplus ⟨u.val.fst, u.property.1⟩ x - Tminus ⟨u.val.snd, u.property.2⟩ x) *
          Tplus v x ∂σ (D i)) ∧
      (∀ w : ↥(Sobolev.h1_subspace V), B u (pair Ω D 0 w) =
        (∑ i : Fin 2, ∫ x, k i * inner ℝ (u.val.snd.snd x) (w.val.snd x)
          ∂volume.restrict ((D i) : Set _)) -
        ∑ i : Fin 2, γ⁻¹ * ∫ x,
          (Tplus ⟨u.val.fst, u.property.1⟩ x - Tminus ⟨u.val.snd, u.property.2⟩ x) *
          Tminus w x ∂σ (D i)) := by
  intro U V σ Tplus Tminus hDU hDV P B hB u
  have hDi (i : Fin 2) : volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n))) ≤
      volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))) := by
    apply Measure.restrict_mono _ le_rfl
    intro x hx
    change x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1
    fin_cases i
    · exact Or.inl hx
    · exact Or.inr hx
  constructor
  · intro v
    exact (hB u (pair Ω D v 0)).trans
      (plus_integrals
        (volume.restrict (U : Set _)) (volume.restrict (V : Set _)) (σ V)
        (fun i => volume.restrict (D i : Set _)) (fun i => σ (D i)) hDi hDV
        u.val.fst.snd v.val.snd u.val.snd.snd
        (fun x => Tplus ⟨u.val.fst, u.property.1⟩ x - Tminus ⟨u.val.snd, u.property.2⟩ x)
        (Tplus v) (Tminus 0) (map_zero Tminus) γ k)
  · intro w
    exact (hB u (pair Ω D 0 w)).trans
      (minus_integrals
        (volume.restrict (U : Set _)) (σ U)
        (fun i => volume.restrict (D i : Set _)) (fun i => σ (D i)) hDU
        u.val.fst.snd u.val.snd.snd w.val.snd
        (fun x => Tplus ⟨u.val.fst, u.property.1⟩ x - Tminus ⟨u.val.snd, u.property.2⟩ x)
        (Tminus w) (Tplus 0) (map_zero Tplus) γ k)

end Section2RobinClauses
end PaperFormalization.Internal

end
