module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic

/-!
# Section 3 representative statements

Statements `section3_c1_representative_statement` and
`section3_lipschitz_representative_statement`.
-/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

/-- A function whose weak gradient on an open set is continuous there has a C¹
representative whose classical gradient is that weak gradient. -/
@[expose] def section3_c1_representative_statement : Prop :=
  ∀ (n : ℕ) (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    Sobolev.has_weak_gradient_on U f G →
    ContinuousOn G (U : Set (EuclideanSpace ℝ (Fin n))) →
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 1 v (U : Set (EuclideanSpace ℝ (Fin n))) ∧
      v =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] f ∧
      ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin n))), ∀ e : EuclideanSpace ℝ (Fin n),
        fderiv ℝ v x e = inner ℝ (G x) e

/-- On a convex open set, a function whose weak gradient is a.e. bounded by M has an
M-Lipschitz representative. -/
@[expose] def section3_lipschitz_representative_statement : Prop :=
  ∀ (n : ℕ) (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (M : ℝ),
    Convex ℝ (U : Set (EuclideanSpace ℝ (Fin n))) →
    Sobolev.has_weak_gradient_on U f G →
    (∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))), ‖G x‖ ≤ M) →
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (U : Set (EuclideanSpace ℝ (Fin n))),
        |v x - v y| ≤ M * ‖x - y‖) ∧
      v =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] f

end PaperFormalization.Internal

end
