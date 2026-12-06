module

public import PaperFormalization.Frozen.Section2BoundaryTrace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Statements: trace through a chart and partial-boundary zero trace

Proof-free proposition definitions. The local abbreviations `E` and `O` denote Euclidean `n`-space
and the type of its open subsets. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal.GT836TraceChart

/-- `E n` is Euclidean `n`-space (local abbreviation). -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- `O n` is the type of open subsets of `E n` (local abbreviation). -/
abbrev O (n : ℕ) := TopologicalSpace.Opens (E n)

/-- Trace through a chart: for a `C¹` map `Φ` with Lipschitz inverse on a
neighbourhood `O'` of `closure W'`, mapping `W'` into `W` and a boundary portion `T' ⊆ ∂W'` into `∂W`,
the trace of the pullback on `T'` is the pullback of the trace (`𝓗^{n-1}`-a.e. on `T'`). -/
def gt836_trace_chart_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (W W' : O n)
    (hWb : Bornology.IsBounded (W : Set (E n))) (hWL : Geometry.has_lipschitz_boundary W)
    (hW'b : Bornology.IsBounded (W' : Set (E n))) (hW'L : Geometry.has_lipschitz_boundary W')
    (Φ Φinv : E n → E n) (O' : Set (E n)) (T' : Set (E n)) (L : ℝ),
  IsOpen O' → closure (W' : Set (E n)) ⊆ O' → 0 < L →
  ContDiffOn ℝ 1 Φ O' → (∀ x ∈ O', ‖fderiv ℝ Φ x‖ ≤ L) →
  (∀ x ∈ O', Φinv (Φ x) = x) → LipschitzOnWith (Real.toNNReal L) Φinv (Φ '' O') →
  Set.MapsTo Φ (W' : Set (E n)) (W : Set (E n)) →
  T' ⊆ frontier (W' : Set (E n)) → Set.MapsTo Φ T' (frontier (W : Set (E n))) →
  ∀ (u : ↥(Sobolev.h1_subspace W)) (U : ↥(Sobolev.h1_subspace W')),
  (U.val.fst : E n → ℝ) =ᵐ[volume.restrict (W' : Set (E n))]
    (fun x => (u.val.fst : E n → ℝ) (Φ x)) →
  (Section2.boundary_trace n hn W' hW'b hW'L U : E n → ℝ) =ᵐ[
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict T']
    (fun x => (Section2.boundary_trace n hn W hWb hWL u : E n → ℝ) (Φ x))

/-- Partial-boundary zero trace on the fixed half ball `W* = B₂ ∩ {x_j > 0}`
gives the GT `zeroOnT W* T*` clause (the clause as in the GT 8.36 input). -/
def gt836_half_ball_zero_trace_statement : Prop :=
  let E := fun n : ℕ => EuclideanSpace ℝ (Fin n)
  let zeroOnT := fun {n : ℕ} (W : TopologicalSpace.Opens (E n))
      (T : Set (E n)) (u : E n → ℝ) =>
    let μ := MeasureTheory.volume.restrict (W : Set (E n))
    ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      ∃ h : E n → E n,
        PaperFormalization.Sobolev.has_weak_gradient_on W (fun x => max (ε * u x) 0) h ∧
        MeasureTheory.MemLp (fun x => max (ε * u x) 0) 2 μ ∧ MeasureTheory.MemLp h 2 μ ∧
        ∃ (v : ℕ → E n → ℝ) (G : ℕ → E n → E n),
          (∀ k : ℕ,
            ContinuousOn (v k) (closure (W : Set (E n))) ∧
            ContinuousOn (G k) (closure (W : Set (E n))) ∧
            (∀ x ∈ (W : Set (E n)), HasFDerivAt (v k) (innerSL ℝ (G k x)) x) ∧
            IsCompact (closure {x : E n | x ∈ closure (W : Set (E n)) ∧ v k x ≠ 0}) ∧
            Disjoint (closure {x : E n | x ∈ closure (W : Set (E n)) ∧ v k x ≠ 0}) T ∧
            PaperFormalization.Sobolev.has_weak_gradient_on W (v k) (G k) ∧
            MeasureTheory.MemLp (v k) 2 μ ∧ MeasureTheory.MemLp (G k) 2 μ) ∧
          Filter.Tendsto (fun k => MeasureTheory.eLpNorm (fun x => v k x - max (ε * u x) 0) 2 μ)
            Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun k => MeasureTheory.eLpNorm (fun x => G k x - h x) 2 μ)
            Filter.atTop (nhds 0)
  ∀ (n : ℕ) (hn : 2 ≤ n) (j : Fin n) (W : TopologicalSpace.Opens (E n)),
  (W : Set (E n)) = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j} →
  ∀ (hWb : Bornology.IsBounded (W : Set (E n))) (hWL : Geometry.has_lipschitz_boundary W)
    (u : ↥(Sobolev.h1_subspace W)),
  (Section2.boundary_trace n hn W hWb hWL u : E n → ℝ) =ᵐ[
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
      {x ∈ Metric.ball (0 : E n) 2 | x j = 0}] 0 →
  zeroOnT W {x ∈ Metric.ball (0 : E n) 2 | x j = 0} (u.val.fst : E n → ℝ)

end PaperFormalization.Internal.GT836TraceChart

end
