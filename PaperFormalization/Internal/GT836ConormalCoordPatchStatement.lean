module

public import PaperFormalization.Internal.GT836LocalConormalStatement

/-! # The coordinate boundary patch proposition (proof-free)

Proof-free statement of the coordinate boundary patch. Consumed by the frame-transport
step that proves `gt836_v10_boundary_patch_statement`; proved separately from the conormal chart, boundary jet, flat equation and flat estimate modules. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

open GT836V12 (gt836_variable_statement)

/-- The coordinate boundary patch (proof-free statement): the boundary patch in a coordinate
frame whose normal variable is `j` (conventions of the conormal chart and flat equation: `b ∘ P = b`, the chart's norm on `B(0, 4R)`),
`W` a coordinate epigraph in `B(0, 4R)`. Route: the conormal chart at `(n, j, β, R, M)` → shrink `s′ = min(s, 2R/L)`
(`D′ = Ψ(B(0,s′)) ⊆ B(0, 4R)` since `Ψ 0 = 0`, `Lip Ψ ≤ L`) → boundary jet → flat equation → flat estimate on `B(0, s′)` (flux
`q̂ = (q∘Ψ)√(1+|∇b|²)`, product Hölder bound) → `gt836_v10_transfer` (radius `s′/(16L)`). -/
def gt836_v10_coordinate_patch_statement : Prop :=
  gt836_variable_statement →
  ∀ (n : ℕ), 2 ≤ n → ∀ (j : Fin n) (β : ℝ≥0), 0 < β → β < 1 →
  ∀ (R M : ℝ), 0 < R → 0 < M →
  ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
  let E := EuclideanSpace ℝ (Fin n)
  let P : E → E := fun x => WithLp.toLp 2 (fun i => if i = j then 0 else x i)
  ∀ (W : TopologicalSpace.Opens E) (b : E → ℝ),
  b 0 = 0 → ContDiffOn ℝ 1 b (Metric.ball (0 : E) (4 * R)) →
  (∀ x ∈ Metric.ball (0 : E) (4 * R), b (P x) = b x) →
  ((⨆ x : Metric.ball (0 : E) (4 * R), ENNReal.ofReal |b x|) +
    (⨆ x : Metric.ball (0 : E) (4 * R), ENNReal.ofReal ‖fderiv ℝ b x‖) +
    eHolderNorm β (fun x : Metric.ball (0 : E) (4 * R) => fderiv ℝ b x) ≤ ENNReal.ofReal M) →
  (∀ x ∈ Metric.ball (0 : E) (4 * R), x ∈ (W : Set E) ↔ b (P x) < x j) →
  ∀ (u : ↥(Sobolev.h1_subspace W)) (q : E → ℝ),
  let G := frontier (W : Set E) ∩ Metric.ball (0 : E) (4 * R)
  ContinuousOn q G →
  ∀ N : ℝ, 0 ≤ N → section3SupNorm G q + section3HolderSeminorm β G q ≤ ENNReal.ofReal N →
  (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball (0 : E) (4 * R) →
    (∫ x, inner ℝ (u.val.snd x) (gradient ψ x) ∂volume.restrict (W : Set E)) =
      ∫ x, q x * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure E).restrict
        (frontier (W : Set E))) →
  let S := (W : Set E) ∩ Metric.ball (0 : E) ρ
  ∃ (v : E → ℝ) (hv : ∀ x ∈ S, DifferentiableAt ℝ v x),
    ContDiffOn ℝ 1 v S ∧ v =ᵐ[volume.restrict S] (u.val.fst : E → ℝ) ∧
    section2C1BetaNorm β S ⟨v, hv⟩ ≤ ENNReal.ofReal C *
      (eLpNorm u.val.fst ∞ (volume.restrict ((W : Set E) ∩ Metric.ball (0 : E) (4 * R))) +
        ENNReal.ofReal N)

end PaperFormalization.Internal
