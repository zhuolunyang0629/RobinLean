module

public import PaperFormalization.Internal.GT836InteriorStatements
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Statement: local conormal `C¹,β` estimate (proof-free)

`gt836_local_conormal_statement` is the proof-free proposition of the local conormal estimate; the
GT 8.36 input is its first hypothesis, `gt836_variable_statement` (see `GT836InteriorStatements`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

open GT836V12 (gt836_variable_statement)

/-- Local conormal `C¹,β` estimate, with the GT 8.36 input `gt836_variable_statement` as its
first hypothesis. -/
def gt836_local_conormal_statement : Prop :=
  ∀ _hGT : gt836_variable_statement,
  let E := fun n : ℕ => EuclideanSpace ℝ (Fin n)
  let O := fun n : ℕ => TopologicalSpace.Opens (E n)
  let sigma := fun {n : ℕ} (W : O n) =>
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
      (frontier (W : Set (E n)))
 ∀
    (n : ℕ), 2 ≤ n → ∀ (β : NNReal), 0 < β → β < 1 →
  ∀ (r M : ℝ), 0 < r → 0 < M →
  ∃ C : ℝ, 0 < C ∧ ∀ (W : O n),
  Bornology.IsBounded (W : Set (E n)) → Geometry.has_lipschitz_boundary W →
  ∀ (a : E n), a ∈ frontier (W : Set (E n)) →
  ∀ (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (b : E (n - 1) → ℝ),
  b 0 = 0 → ContDiffOn ℝ 1 b (Metric.ball 0 r) →
  (Section3.section3SupNorm (Metric.ball 0 r) b +
    Section3.section3SupNorm (Metric.ball 0 r) (fderiv ℝ b) +
    Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M) →
  (∀ (y : E (n - 1)) (t : ℝ), ‖y‖ < r → |t| < r →
    (a + Q.symm (WithLp.toLp 2 (y, t)) ∈ (W : Set (E n)) ↔ b y < t)) →
  ∀ (u : ↥(Sobolev.h1_subspace W)) (q : E n → ℝ),
  let G := frontier (W : Set (E n)) ∩ Metric.ball a r
  let N := Section3.section3SupNorm G q + Section3.section3HolderSeminorm β G q
  ContinuousOn q G → N < ⊤ →
  (∀ ψ : E n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Metric.ball a r →
    (∫ x, inner ℝ (u.val.snd x) (gradient ψ x) ∂volume.restrict (W : Set (E n))) =
      ∫ x, q x * ψ x ∂sigma W) →
  let S := (W : Set (E n)) ∩ Metric.ball a (r / (8 * (M + 1)))
  ∃ (v : E n → ℝ) (hv : ∀ x ∈ S, DifferentiableAt ℝ v x),
    ContDiffOn ℝ 1 v S ∧ v =ᵐ[volume.restrict S] (u.val.fst : E n → ℝ) ∧
    section2C1BetaNorm β S ⟨v, hv⟩ ≤
      ENNReal.ofReal C *
        (eLpNorm u.val.fst ∞ (volume.restrict ((W : Set (E n)) ∩ Metric.ball a r)) + N)

end PaperFormalization.Internal

end
