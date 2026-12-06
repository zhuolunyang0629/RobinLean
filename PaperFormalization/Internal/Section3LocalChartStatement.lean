module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Internal.Section4FlatteningTransport
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Determinant

/-! # Section 3 statement: the local chart

Proof-free proposition definition. The theorem proving it is
`section3_local_chart` in `Section3LocalChart`. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- The local chart `Ψ z = X(T z)` with `T z = Q⁻¹(ξ + r z', (ε/r) z_n)` maps the base
slab `P ρ = {‖z'‖ < ρ, |z_n| < r}` bijectively onto the gap patch of tangential radius ρ r,
with `DΨ = r M`, `M` and `M⁻¹` bounded and `M` Lipschitz on `P 2`, uniformly in ε, ξ, h. -/
@[expose] def section3_local_chart_statement : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (R c₁ c₂ : ℝ), 0 < R → 0 < c₁ → 0 < c₂ →
  ∃ κ K : ℝ, 0 < κ ∧ κ ≤ K ∧
  ∀ (ε : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ξ : EuclideanSpace ℝ (Fin (n - 1))),
    0 < ε → section3_graph_geometry R c₁ c₂ h → ξ ∈ Metric.ball 0 R →
    let r := section3Scale ε ξ
    ‖ξ‖ + 2 * r ≤ R →
    let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      Q.symm (WithLp.toLp 2 (ξ + r • (Q z).fst, (ε / r) * (Q z).snd))
    let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      section4FlatteningMap ε (h 0) (h 1) a Q (T z)
    let P : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun ρ =>
      {z | ‖(Q z).fst‖ < ρ ∧ |(Q z).snd| < r}
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ 2 →
      Set.BijOn Ψ (P ρ) (section3GapSet Set.univ a Q ε R h ξ (ρ * r))) ∧
    ContDiffOn ℝ 1 Ψ (P 2) ∧
    (∀ z ∈ P 2, ‖fderiv ℝ Ψ z‖ ≤ K * r) ∧
    (∀ z ∈ P 2, κ * r ^ n ≤ |LinearMap.det (fderiv ℝ Ψ z).toLinearMap| ∧
      |LinearMap.det (fderiv ℝ Ψ z).toLinearMap| ≤ K * r ^ n) ∧
    (∀ z ∈ P 2, ∀ w ∈ P 2,
      ‖r⁻¹ • fderiv ℝ Ψ z - r⁻¹ • fderiv ℝ Ψ w‖ ≤ K * ‖z - w‖) ∧
    ∃ Ψinv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 Ψinv (section3GapSet Set.univ a Q ε R h ξ (2 * r)) ∧
      (∀ z ∈ P 2, Ψinv (Ψ z) = z) ∧
      (∀ x ∈ section3GapSet Set.univ a Q ε R h ξ (2 * r), Ψ (Ψinv x) = x) ∧
      (∀ x ∈ section3GapSet Set.univ a Q ε R h ξ (2 * r),
        ‖fderiv ℝ Ψinv x‖ ≤ K / r) ∧
      (∀ x ∈ section3GapSet Set.univ a Q ε R h ξ (2 * r),
        ∀ y ∈ section3GapSet Set.univ a Q ε R h ξ (2 * r),
        ‖Ψinv x - Ψinv y‖ ≤ K / r * ‖x - y‖)

end PaperFormalization.Internal
