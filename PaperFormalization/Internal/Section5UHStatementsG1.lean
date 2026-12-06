module

public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3LocalRobinSolution

/-! # The global-to-local Robin passage as a proposition

`section5_global_to_local_robin_statement` states that the global Robin solution restricted to a full gap chart is a Section 3 local Robin solution
whose face datum is the continuous inclusion representative. -/

set_option autoImplicit false

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

public section

namespace PaperFormalization.Internal

/-- The global Robin solution restricted to the full gap chart is a Section 3 local Robin
solution whose datum is the continuous inclusion representative on the faces. -/
@[expose] def section5_global_to_local_robin_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
    γ hγ k hk φ u →
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
  ∀ (ε R : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  0 < ε → 0 < R → (∀ i, ContinuousOn (h i) (Metric.ball 0 R)) →
  Section3.section3GapSet Set.univ a Q ε R h 0 R ⊆ U →
  (∀ i, Section3.section3Graph a Q ε R h i ⊆ frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) →
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R h 0 R →
  ∀ vMinus : EuclideanSpace ℝ (Fin n) → ℝ,
  (∀ i, ContinuousOn vMinus (closure (D i : Set (EuclideanSpace ℝ (Fin n))))) →
  vMinus =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)]
    (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  ∃ w : ↥(Sobolev.h1_subspace W),
    (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R γ h
      (fun i t => vMinus (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)))) w

end PaperFormalization.Internal

end
