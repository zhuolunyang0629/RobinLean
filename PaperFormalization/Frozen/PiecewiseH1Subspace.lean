module

public import PaperFormalization.Frozen.H1Subspace

/-!
# Piecewise H¹ space for the exterior and the inclusion union

The two phase functions are independent. The carrier imposes no trace
condition; its norm is the sum in quadrature of the two H¹ norms.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace PaperFormalization.Sobolev

/-- The closed space of exterior and inclusion-union H¹ pairs. -/
noncomputable def piecewise_h1_subspace {d : ℕ}
    (Ω D₁ D₂ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
      ⟨(Ω : Set (EuclideanSpace ℝ (Fin d))) \
        closure ((D₁ : Set (EuclideanSpace ℝ (Fin d))) ∪ D₂),
        Ω.isOpen.sdiff isClosed_closure⟩
    ClosedSubmodule ℝ (WithLp 2
      (WithLp 2
        (Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) ×
         Lp (EuclideanSpace ℝ (Fin d)) 2
           (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))) ×
       WithLp 2
        (Lp ℝ 2 (volume.restrict
          ((D₁ : Set (EuclideanSpace ℝ (Fin d))) ∪ D₂)) ×
         Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict
          ((D₁ : Set (EuclideanSpace ℝ (Fin d))) ∪ D₂))))) :=
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin d))) \
      closure ((D₁ : Set (EuclideanSpace ℝ (Fin d))) ∪ D₂),
      Ω.isOpen.sdiff isClosed_closure⟩
  (h1_subspace U).comap (WithLp.fstL 2 ℝ _ _) ⊓
    (h1_subspace (D₁ ⊔ D₂)).comap (WithLp.sndL 2 ℝ _ _)

end PaperFormalization.Sobolev

end
