module

public import PaperFormalization.Internal.GT836InteriorStatements
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Statement: flat conormal `C¹,β` estimate (proof-free) -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

open PaperFormalization in
open GT836V12 (gt836_variable_statement) in
/-- Flat conormal `C¹,β` estimate (the core of the local conormal estimate): on the half ball `H_s` with `C^β` coefficients
(elliptic, mixed entries zero and `A_jj = 1` on the plane) and a `C^β` flat flux `q̂`, the solution is
`C¹,β` on the half ball of radius `s/8` with `C` chosen before `A`, `U`, `q̂`. Proof: normal lift on `B(s/2)` + flux absorption on `B(s/4)` + sign
reflection + empty boundary portion + the GT input (`W = B(s/4)`, `S = B(s/8)`, `T = ∅`, `d' = s/8`) + restoring the lift. -/
def gt836_flat_conormal_estimate_statement : Prop :=
  gt836_variable_statement →
  ∀ (n : ℕ), 2 ≤ n → ∀ (j : Fin n) (β : ℝ≥0), 0 < β → β < 1 →
  ∀ (s lam K : ℝ), 0 < s → 0 < lam → 0 < K →
  ∃ C : ℝ, 0 < C ∧
  let E := EuclideanSpace ℝ (Fin n)
  let Ts : Set E := {y ∈ Metric.ball (0 : E) s | y j = 0}
  let H8 : Set E := {y ∈ Metric.ball (0 : E) (s / 8) | 0 < y j}
  ∀ (Hs : TopologicalSpace.Opens E) (A : Fin n → Fin n → E → ℝ) (U : E → ℝ) (DU : E → E) (qh : E → ℝ),
  (Hs : Set E) = {y ∈ Metric.ball (0 : E) s | 0 < y j} →
  (∀ y ∈ Metric.ball (0 : E) s, ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ∑ i : Fin n, ∑ k : Fin n, A i k y * ξ i * ξ k) →
  (∀ i k : Fin n, (⨆ x : Metric.ball (0 : E) s, ENNReal.ofReal |A i k x|) +
      eHolderNorm β (fun x : Metric.ball (0 : E) s => A i k x) ≤ ENNReal.ofReal K) →
  (∀ y ∈ Ts, A j j y = 1 ∧ ∀ i : Fin n, i ≠ j → A i j y = 0 ∧ A j i y = 0) →
  Sobolev.has_weak_gradient_on Hs U DU →
  MemLp U 2 (volume.restrict (Hs : Set E)) →
  MemLp DU 2 (volume.restrict (Hs : Set E)) →
  ContinuousOn qh Ts →
  ∀ N : ℝ, 0 ≤ N →
  (⨆ x : Ts, ENNReal.ofReal |qh x|) + eHolderNorm β (fun x : Ts => qh x) ≤ ENNReal.ofReal N →
  (∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Metric.ball (0 : E) s →
    (∫ y, (∑ i, ∑ k, A i k y * DU y k *
      (fderiv ℝ ψ y) (PiLp.single 2 i (1 : ℝ))) ∂volume.restrict (Hs : Set E)) =
    ∫ y, qh y * ψ y ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure E).restrict Ts) →
  ∃ (V : E → ℝ) (hV : ∀ x ∈ H8, DifferentiableAt ℝ V x),
    ContDiffOn ℝ 1 V H8 ∧
    V =ᵐ[volume.restrict H8] U ∧
    Section2.section2C1BetaNorm β H8 ⟨V, hV⟩ ≤
      ENNReal.ofReal C * (eLpNorm U ∞ (volume.restrict (Hs : Set E)) + ENNReal.ofReal N)

end PaperFormalization.Internal

end
