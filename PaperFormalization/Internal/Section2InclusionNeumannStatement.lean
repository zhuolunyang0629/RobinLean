module

public import PaperFormalization.Internal.GT836InteriorStatements
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Statements: Neumann `C¹,β` estimate on a translate of a fixed `C²,σ` inclusion (proof-free)

`inclusion_neumann_c1beta_statement` and `inclusion_neumann_c1beta_of_inputs_statement` are
proof-free propositions; the GT 8.36 input is the copy `GT836V12.gt836_variable_statement`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4

namespace PaperFormalization.Internal

open GT836V12 (gt836_variable_statement)

/-- Neumann `C¹,β` estimate on a translate of a fixed `C²,σ` inclusion. -/
def inclusion_neumann_c1beta_statement : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (σ β : ℝ≥0), 0 < β → β < 1 →
  ∀ (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin n))) →
  (∀ x ∈ frontier (B : Set (EuclideanSpace ℝ (Fin n))),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (B : Set (EuclideanSpace ℝ (Fin n))) ↔ q.val y < z)) →
  ∃ C : ℝ, 0 < C ∧
  ∀ (c : EuclideanSpace ℝ (Fin n)) (D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  (D : Set (EuclideanSpace ℝ (Fin n))) = (fun x => x + c) '' (B : Set (EuclideanSpace ℝ (Fin n))) →
  ∀ (w : ↥(Sobolev.h1_subspace D)) (q : EuclideanSpace ℝ (Fin n) → ℝ) (Kw Kq : ℝ),
  0 ≤ Kw → 0 ≤ Kq →
  ContinuousOn q (frontier (D : Set (EuclideanSpace ℝ (Fin n)))) →
  Section3.section3HolderNorm β (frontier (D : Set (EuclideanSpace ℝ (Fin n)))) q ≤ ENNReal.ofReal Kq →
  eLpNorm (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∞ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) ≤
    ENNReal.ofReal Kw →
  (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x, inner ℝ (w.val.snd x) (gradient ψ x) ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ x, q x * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (D : Set (EuclideanSpace ℝ (Fin n))))) →
  ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiffOn ℝ 1 v (D : Set (EuclideanSpace ℝ (Fin n))) ∧
    v =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    Section3.section3SupNorm (D : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ v) +
      Section3.section3HolderSeminorm β (D : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ v) ≤
        ENNReal.ofReal (C * (Kw + Kq))

/-- The inclusion Neumann `C¹,β` estimate (GT 8.36 only: the flux is a given `C^β` datum, no Robin coupling). -/
def inclusion_neumann_c1beta_of_inputs_statement : Prop :=
  gt836_variable_statement → inclusion_neumann_c1beta_statement

end PaperFormalization.Internal

end
