module

public import PaperFormalization.Internal.Section3NeumannFormCoeff
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Internal.Section4FlatteningTransport
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! Section 3 Neumann form: the Neumann-form identity for the coefficients of
`Section3NeumannFormCoeff` (statement only; the face-integral and fibre-endpoint instances are premises). -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- The identity (staged). For the coefficients of `Section3NeumannFormCoeff`, the pulled-back
local Robin solution satisfies the Neumann-form identity on the base slab, for smooth compactly
supported tests in the open cylinder (not vanishing on the faces). The two premises before `ξ` are
the instances, for the present data, of the face-integral and fibre-endpoint statements `section3_face_integral_statement`
(Appendix A, at `W := ↑W`) and `section3_trace_fibre_endpoints_statement` (at `u`). -/
@[expose] def section3_neumann_form_identity_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (γ R c₁ c₂ ε : ℝ),
    0 < β → 0 < γ → 0 < R → 0 < c₁ → 0 < c₂ → 0 < ε →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    section3_graph_geometry R c₁ c₂ h →
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R →
  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W)),
    (∀ i, section3HolderNorm β (Metric.ball 0 R) (g i) < (∞ : ℝ≥0∞)) →
    section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u →
  (∀ (i : Fin 2),
      (∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        (∫ x, f x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))) =
          ∫ t in Metric.ball 0 R,
            f (a + Q.symm (WithLp.toLp 2
              (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) *
            Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) ∧
      (∀ f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
        (∫⁻ x, f x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))) =
          ∫⁻ t in Metric.ball 0 R,
            ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) *
              f (a + Q.symm (WithLp.toLp 2
                (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))))) →
  (let X := section4FlatteningMap ε (h 0) (h 1) a Q
      let V : EuclideanSpace ℝ (Fin n) → ℝ := fun y => u.val.fst (X y)
      let DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y =>
        (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (u.val.snd (X y))
      let v := fun (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) =>
        V (Q.symm (WithLp.toLp 2 (t, z)))
      let dv := fun (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) =>
        (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd
      let tr := fun (i : Fin 2) (t : EuclideanSpace ℝ (Fin (n - 1))) =>
        Section2.boundary_trace n hn W hb hl u
          (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)))
      ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R),
        ∀ w : ℝ → ℝ,
          w =ᵐ[volume.restrict (Set.Ioo (-ε) ε)] v t →
          ContinuousOn w (Set.Icc (-ε) ε) →
          (∀ z₁ ∈ Set.Icc (-ε) ε, ∀ z₂ ∈ Set.Icc (-ε) ε,
            w z₂ - w z₁ = ∫ z in z₁..z₂, dv t z) →
          w ε = tr 0 t ∧ w (-ε) = tr 1 t) →
  ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
    let r := section3Scale ε ξ
    ‖ξ‖ + 2 * r ≤ R →
    let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      Q.symm (WithLp.toLp 2 (ξ + r • (Q z).fst, (ε / r) * (Q z).snd))
    let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      section4FlatteningMap ε (h 0) (h 1) a Q (T z)
    let P : Set (EuclideanSpace ℝ (Fin n)) := {z | ‖(Q z).fst‖ < 2 ∧ |(Q z).snd| < r}
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z => u.val.fst (Ψ z)
    let Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) (u.val.snd (Ψ z))
    ∀ ζ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ →
      HasCompactSupport ζ → tsupport ζ ⊆ {z | ‖(Q z).fst‖ < 2} →
      ∫ z in P, (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z) +
          w z • section3NFDrift γ h Q ξ r z - section3NFFlux γ h g Q ξ r z) =
        ∫ z in P, (inner ℝ (-section3NFDrift γ h Q ξ r z) (Dw z) +
          section3NFZeroth γ h Q ξ r z * w z - section3NFSource γ h g Q ξ r z) * ζ z

end PaperFormalization.Internal
