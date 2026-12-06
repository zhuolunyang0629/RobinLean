module

public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Statement: transformed conormal equation on the flat half ball (proof-free)
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace PaperFormalization.Internal

open PaperFormalization

/-- Transformed conormal equation on the flat half ball. The chart data are exactly the conclusions
of `gt836_conormal_chart`; the physical domain is a coordinate-`j` epigraph in the
ball `B(0, 4r)` containing the chart image. Output: `U = u ∘ Ψ` is `H¹` on the half ball with the adjoint
weak gradient, and satisfies the flat conormal identity with matrix `A` and flux density
`q̂(y) = q(Ψ y) √(1 + |∇b(y)|²)`. -/
def gt836_flat_conormal_equation_statement : Prop :=
  ∀ (n : ℕ) (j : Fin n) (s r L : ℝ), 0 < s → s < r → 0 < L →
  let E := EuclideanSpace ℝ (Fin n)
  let e : E := PiLp.single 2 j (1 : ℝ)
  let P : E → E := fun x => WithLp.toLp 2 (fun i => if i = j then 0 else x i)
  let Ts : Set E := {y ∈ Metric.ball (0 : E) s | y j = 0}
  ∀ (Hs W : TopologicalSpace.Opens E) (b : E → ℝ) (D : TopologicalSpace.Opens E) (Ψ χ : E → E),
  (Hs : Set E) = {y ∈ Metric.ball (0 : E) s | 0 < y j} →
  ContDiffOn ℝ 1 b (Metric.ball (0 : E) (4 * r)) →
  (∀ x ∈ Metric.ball (0 : E) (4 * r), b (P x) = b x) →
  (∀ x ∈ Metric.ball (0 : E) (4 * r), x ∈ (W : Set E) ↔ b (P x) < x j) →
  (D : Set E) ⊆ Metric.ball (0 : E) (4 * r) →
  Set.BijOn Ψ (Metric.ball (0 : E) s) (D : Set E) →
  (∀ y ∈ Metric.ball (0 : E) s, χ (Ψ y) = y) →
  (∀ x ∈ (D : Set E), Ψ (χ x) = x) →
  ContDiffOn ℝ 1 Ψ (Metric.ball (0 : E) s) →
  ContDiffOn ℝ 1 χ (D : Set E) →
  (∀ y ∈ Metric.ball (0 : E) s, ‖fderiv ℝ Ψ y‖ ≤ L) →
  (∀ x ∈ (D : Set E), ‖fderiv ℝ χ x‖ ≤ L) →
  (∀ y ∈ Metric.ball (0 : E) s, (0 < y j ↔ b (P (Ψ y)) < Ψ y j) ∧ (y j = 0 ↔ Ψ y j = b (P (Ψ y)))) →
  (∀ y ∈ Metric.ball (0 : E) s, y j = 0 →
    Ψ y = y + b y • e ∧ (fderiv ℝ Ψ y) e = e - gradient b y) →
  ∀ (u : ↥(Sobolev.h1_subspace W)) (q : E → ℝ),
  ContinuousOn q (frontier (W : Set E) ∩ (D : Set E)) →
  (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ (D : Set E) →
    (∫ x, inner ℝ (u.val.snd x) (gradient ψ x) ∂volume.restrict (W : Set E)) =
      ∫ x, q x * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure E).restrict
        (frontier (W : Set E))) →
  let U : E → ℝ := fun y => (u.val.fst : E → ℝ) (Ψ y)
  let DU : E → E := fun y => (ContinuousLinearMap.adjoint (fderiv ℝ Ψ y)) (u.val.snd (Ψ y))
  let A := fun i k y =>
    |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| *
      ∑ l : Fin n,
        ((fderiv ℝ χ (Ψ y)) (PiLp.single 2 l (1 : ℝ))) i *
        ((fderiv ℝ χ (Ψ y)) (PiLp.single 2 l (1 : ℝ))) k
  let qh : E → ℝ := fun y => q (Ψ y) * Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2)
  Sobolev.has_weak_gradient_on Hs U DU ∧
  MemLp U 2 (volume.restrict (Hs : Set E)) ∧
  MemLp DU 2 (volume.restrict (Hs : Set E)) ∧
  ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Metric.ball (0 : E) s →
    (∫ y, (∑ i, ∑ k, A i k y * DU y k *
      (fderiv ℝ ψ y) (PiLp.single 2 i (1 : ℝ))) ∂volume.restrict (Hs : Set E)) =
    ∫ y, qh y * ψ y ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure E).restrict Ts

end PaperFormalization.Internal

end
