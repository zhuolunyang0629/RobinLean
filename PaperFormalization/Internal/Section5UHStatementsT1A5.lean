module

public import PaperFormalization.Frozen.Section2BoundaryTrace

/-! # Local trace identification as a proposition (Lemma 5.5)

`local_trace_continuous_statement` states that the trace is continuous near a closed boundary portion. -/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

public section

namespace PaperFormalization.Internal

/-- Local trace identification: the chosen trace agrees with a representative that is continuous
on the closure near a closed boundary portion Γ. -/
@[expose] def local_trace_continuous_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (u : ↥(Sobolev.h1_subspace W)) (v : EuclideanSpace ℝ (Fin n) → ℝ),
  IsClosed Γ → Γ ⊆ frontier (W : Set (EuclideanSpace ℝ (Fin n))) →
  (∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ Γ ⊆ O ∧
    ContinuousOn v (closure (W : Set (EuclideanSpace ℝ (Fin n))) ∩ O)) →
  v =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (Section2.boundary_trace n hn W hb hl u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict Γ] v

end PaperFormalization.Internal
