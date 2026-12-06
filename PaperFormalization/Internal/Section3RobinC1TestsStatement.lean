module

public import PaperFormalization.Frozen.Section3LocalRobinSolution

/-! # C¹ tests in the frozen local Robin identity (statement)

`section3_robin_c1_tests_statement` is the statement that the frozen weak Robin identity extends to
`C¹` tests, as a proof-free proposition.
It is proved in `PaperFormalization.Internal.Section3RobinC1Tests`. -/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- The frozen weak Robin identity (stated for C^∞ tests vanishing on the lateral
cylinder) extends to compactly supported C¹ tests vanishing on a collar of the lateral wall. -/
@[expose] def section3_robin_c1_tests_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R γ : ℝ) (h g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W)),
    section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u →
    let T := Section2.boundary_trace n hn W hb hl
    let faceMeasure := fun i : Fin 2 =>
      (Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict
          (section3Graph a Q ε R h i ∩
            frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∃ η : ℝ, 0 < η ∧
        ∀ x : EuclideanSpace ℝ (Fin n), R - η ≤ ‖(Q (x - a)).fst‖ → ψ x = 0) →
      Integrable (fun x => (fderiv ℝ ψ x) (u.val.snd x))
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) ∧
      (∀ i : Fin 2, Integrable
        (fun x => (T u x - g i (Q (x - a)).fst) * ψ x) (faceMeasure i)) ∧
      (∫ x, (fderiv ℝ ψ x) (u.val.snd x)
        ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) +
      ∑ i : Fin 2, γ⁻¹ * ∫ x, (T u x - g i (Q (x - a)).fst) * ψ x
        ∂faceMeasure i = 0

end PaperFormalization.Internal

end
