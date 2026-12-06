module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Dong Corollary 2.7 on balls of radius in `[ρ₀, 1]` (statement)

`section3_dong_ball_statement` is the statement of Dong Corollary 2.7 on balls, as a proof-free proposition.
Operator-valued coefficients with pointwise bounds, a laminate direction given by a linear
isometry `P`, and any ball `B(z₀, ρ)` with `ρ₀ ≤ ρ ≤ 1`; the constant `N` depends only on
`(n, β, ν, K, ρ₀)`. It is proved from the Dong proposition in
`PaperFormalization.Internal.Section3DongBall`. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization

/-- The Dong proposition on arbitrary balls `B(z₀, ρ)`, `ρ₀ ≤ ρ ≤ 1`, with
laminate direction `(P z).snd`. -/
@[expose] def section3_dong_ball_statement : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (β : ℝ≥0), 0 < β → β < 1 →
  ∀ (ν K ρ₀ : ℝ), 0 < ν → 0 < K → 0 < ρ₀ → ρ₀ ≤ 1 →
  ∃ N : ℝ, 0 < N ∧
  ∀ (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (z₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ), ρ₀ ≤ ρ → ρ ≤ 1 →
  ∀ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
    (U : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball z₀ ρ →
  ∀ (A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (B b F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c f w : EuclideanSpace ℝ (Fin n) → ℝ)
    (Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (MF MF' Mf : ℝ),
    let S := Metric.ball z₀ ρ
    let μ := volume.restrict S
    AEStronglyMeasurable A μ → AEStronglyMeasurable B μ → AEStronglyMeasurable b μ →
    AEStronglyMeasurable c μ → AEStronglyMeasurable F μ → AEStronglyMeasurable f μ →
    (∀ x ∈ S, ‖A x‖ ≤ K ∧ ∀ v, ν * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) →
    (∀ x ∈ S, ‖B x‖ ≤ K ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K) →
    (∀ x ∈ S, ∀ y ∈ S, (P x).snd = (P y).snd →
      ‖A x - A y‖ ≤ K * dist x y ^ (β : ℝ) ∧ ‖B x - B y‖ ≤ K * dist x y ^ (β : ℝ)) →
    (∀ x ∈ S, ‖F x‖ ≤ MF ∧ |f x| ≤ Mf) →
    (∀ x ∈ S, ∀ y ∈ S, (P x).snd = (P y).snd → ‖F x - F y‖ ≤ MF' * dist x y ^ (β : ℝ)) →
    Sobolev.has_weak_gradient_on U w Dw → MemLp w 2 μ → MemLp Dw 2 μ →
    (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ S →
      ∫ x in S, (fderiv ℝ ψ x) (A x (Dw x) + w x • B x - F x) =
        ∫ x in S, (inner ℝ (b x) (Dw x) + c x * w x - f x) * ψ x) →
    ∃ (Gr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (V : EuclideanSpace ℝ (Fin n) → ℝ),
      Gr =ᵐ[volume.restrict (Metric.ball z₀ (ρ / 2))] Dw ∧
      V =ᵐ[volume.restrict (Metric.ball z₀ (ρ / 2))]
        (fun x => (P (A x (Dw x) + w x • B x - F x)).snd) ∧
      let Mrhs := N * (MF + MF' + Mf + (eLpNorm w 2 μ).toReal)
      (∀ x ∈ Metric.ball z₀ (ρ / 2), ‖Gr x‖ ≤ Mrhs) ∧
      (∀ x ∈ Metric.ball z₀ (ρ / 2), ∀ y ∈ Metric.ball z₀ (ρ / 2),
        ‖(P (Gr x)).fst - (P (Gr y)).fst‖ ≤ Mrhs * dist x y ^ (β : ℝ) ∧
        |V x - V y| ≤ Mrhs * dist x y ^ (β : ℝ))

end PaperFormalization.Internal

end
