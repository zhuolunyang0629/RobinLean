module

public import PaperFormalization.Internal.GT836LocalConormalStatement
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Separated regularity: the local trace identification and the local conormal estimate as propositions

`section2SepRegLocalTraceProp` has the body of `local_trace_continuous_statement`
(Lemma 5.5, `Section5UHLocalTrace`); `section2SepRegV10Prop` is the part of the local conormal estimate
`gt836_local_conormal_statement` after its constant (with its `let`s unfolded). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- Local trace identification (Lemma 5.5), as a proposition with the body of
`local_trace_continuous_statement`. -/
@[expose] def section2SepRegLocalTraceProp : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (u : ↥(Sobolev.h1_subspace W))
    (v : EuclideanSpace ℝ (Fin n) → ℝ),
  IsClosed Γ → Γ ⊆ frontier (W : Set (EuclideanSpace ℝ (Fin n))) →
  (∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ Γ ⊆ O ∧
    ContinuousOn v (closure (W : Set (EuclideanSpace ℝ (Fin n))) ∩ O)) →
  v =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
    (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (Section2.boundary_trace n hn W hb hl u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict Γ] v

/-- The local conormal estimate (`gt836_local_conormal_statement`) after its constant. -/
@[expose] def section2SepRegV10Prop (n : ℕ) (β : ℝ≥0) (r M C : ℝ) : Prop :=
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))) → Geometry.has_lipschitz_boundary W →
  ∀ (a : EuclideanSpace ℝ (Fin n)), a ∈ frontier (W : Set (EuclideanSpace ℝ (Fin n))) →
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  b 0 = 0 → ContDiffOn ℝ 1 b (Metric.ball 0 r) →
  (Section3.section3SupNorm (Metric.ball 0 r) b +
    Section3.section3SupNorm (Metric.ball 0 r) (fderiv ℝ b) +
    Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M) →
  (∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r → |t| < r →
    (a + Q.symm (WithLp.toLp 2 (y, t)) ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔ b y < t)) →
  ∀ (u : ↥(Sobolev.h1_subspace W)) (q : EuclideanSpace ℝ (Fin n) → ℝ),
  ContinuousOn q (frontier (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball a r) →
  Section3.section3SupNorm (frontier (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball a r) q +
    Section3.section3HolderSeminorm β
      (frontier (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball a r) q < ⊤ →
  (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Metric.ball a r →
    (∫ x, inner ℝ (u.val.snd x) (gradient ψ x)
        ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ x, q x * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict
          (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) →
  ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (hv : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball a (r / (8 * (M + 1))),
      DifferentiableAt ℝ v x),
    ContDiffOn ℝ 1 v ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball a (r / (8 * (M + 1)))) ∧
    v =ᵐ[volume.restrict ((W : Set (EuclideanSpace ℝ (Fin n))) ∩
      Metric.ball a (r / (8 * (M + 1))))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    section2C1BetaNorm β ((W : Set (EuclideanSpace ℝ (Fin n))) ∩
      Metric.ball a (r / (8 * (M + 1)))) ⟨v, hv⟩ ≤
      ENNReal.ofReal C *
        (eLpNorm u.val.fst ∞ (volume.restrict ((W : Set (EuclideanSpace ℝ (Fin n))) ∩
          Metric.ball a r)) +
          (Section3.section3SupNorm
              (frontier (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball a r) q +
            Section3.section3HolderSeminorm β
              (frontier (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball a r) q))

/-- The local conormal estimate with its constant chosen first, as `section2SepRegV10Prop`. -/
theorem section2_sep_reg_v10 (hV10 : gt836_local_conormal_statement)
    (hGT : GT836V12.gt836_variable_statement) (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ1 : β < 1) (r M : ℝ) (hr : 0 < r) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ section2SepRegV10Prop n β r M C := by
  have hV := hV10 hGT
  dsimp only at hV
  exact hV n hn β hβ0 hβ1 r M hr hM

end PaperFormalization.Internal

end
