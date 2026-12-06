module

public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section2BoundaryTrace

/-! # Local weak Robin solution on the gap -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Section3

def section3_is_local_robin_solution
    (n : ℕ) (hn : 2 ≤ n)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R γ : ℝ) (h g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W)) : Prop :=
  let T := Section2.boundary_trace n hn W hb hl
  let faceMeasure := fun i : Fin 2 =>
    (Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict
        (section3Graph a Q ε R h i ∩
          frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ ∞ ψ →
    (∀ x : EuclideanSpace ℝ (Fin n), ‖(Q (x - a)).fst‖ = R → ψ x = 0) →
    Integrable (fun x => (fderiv ℝ ψ x) (u.val.snd x))
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (∀ i : Fin 2, Integrable
      (fun x => (T u x - g i (Q (x - a)).fst) * ψ x) (faceMeasure i)) ∧
    (∫ x, (fderiv ℝ ψ x) (u.val.snd x)
      ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) +
    ∑ i : Fin 2, γ⁻¹ * ∫ x, (T u x - g i (Q (x - a)).fst) * ψ x
      ∂faceMeasure i = 0

end PaperFormalization.Section3

end
