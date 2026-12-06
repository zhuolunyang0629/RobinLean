module

public import PaperFormalization.Internal.GT836InteriorStatements
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Statement: outer Dirichlet `C¹,β` estimate (proof-free)

`gt836_outer_dirichlet_statement` is the proof-free proposition of the outer Dirichlet estimate; the
GT 8.36 input is its first hypothesis, `gt836_variable_statement` (see `GT836InteriorStatements`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

open GT836V12 (gt836_variable_statement)

/-- Outer Dirichlet `C¹,β` estimate, with the GT 8.36 input as its first hypothesis. -/
def gt836_outer_dirichlet_statement : Prop :=
  ∀ _hGT : gt836_variable_statement,
  let E := fun n : ℕ => EuclideanSpace ℝ (Fin n)
  let O := fun n : ℕ => TopologicalSpace.Opens (E n)
  ∀ (n : ℕ) (hn : 2 ≤ n) (β : NNReal), 0 < β → β < 1 →
  ∀ r M : ℝ, 0 < r → 0 < M →
  ∃ C : ℝ, 0 < C ∧
  ∀ (W : O n) (hWb : Bornology.IsBounded (W : Set (E n)))
    (hWL : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (a : E n), a ∈ frontier (W : Set (E n)) →
  ∀ (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (b : E (n - 1) → ℝ),
  b 0 = 0 → ContDiffOn ℝ 1 b (Metric.ball 0 r) →
  (Section3.section3SupNorm (Metric.ball 0 r) b +
    Section3.section3SupNorm (Metric.ball 0 r) (fderiv ℝ b) +
    Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M) →
  (∀ (y : E (n - 1)) (t : ℝ), ‖y‖ < r → |t| < r →
    (a + Q.symm (WithLp.toLp 2 (y, t)) ∈ (W : Set (E n)) ↔ b y < t)) →
  ∀ (u : ↥(Sobolev.h1_subspace W)) (F : E n → ℝ) (hF : ContDiff ℝ 1 F),
  let NF := Section2.section2C1BetaNorm β Set.univ
    ⟨F, fun x _ => hF.differentiable_one x⟩
  NF < ⊤ →
  let G := frontier (W : Set (E n)) ∩ Metric.ball a r
  (Section2.boundary_trace n hn W hWb hWL u : E n → ℝ) =ᵐ[
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict G] F →
  (∀ ψ : E n → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ (W : Set (E n)) ∩ Metric.ball a r →
    (∫ x, inner ℝ (u.val.snd x) (gradient ψ x)
      ∂volume.restrict (W : Set (E n))) = 0) →
  let S := (W : Set (E n)) ∩ Metric.ball a (r / (8 * (M + 1)))
  ∃ (v : E n → ℝ) (hv : ∀ x ∈ S, DifferentiableAt ℝ v x),
    ContDiffOn ℝ 1 v S ∧
    v =ᵐ[volume.restrict S] (u.val.fst : E n → ℝ) ∧
    Section2.section2C1BetaNorm β S ⟨v, hv⟩ ≤
      ENNReal.ofReal C *
        (eLpNorm u.val.fst ∞ (volume.restrict ((W : Set (E n)) ∩ Metric.ball a r)) + NF)

end PaperFormalization.Internal

end
