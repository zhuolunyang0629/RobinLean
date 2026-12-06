module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Internal.Section4FlatteningTransport
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Section 3 statement: the pulled-back Neumann form

Proof-free proposition definition. The theorem proving it is
`section3_neumann_form` in `Section3NeumannForm`. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- Pulling a local Robin solution back by the local chart Ψ and converting both Robin
face terms into slab integrals with the vertical interpolants `(z_n ± r)/(2r)` gives a
divergence-form equation on `P = {‖z'‖ < 2, |z_n| < r}` whose tests need not vanish on the faces;
the coefficients are bounded/elliptic/Lipschitz with constants before γ ≥ γ₀ and ε, and the forcing
is controlled by the rescaled data `D`. -/
@[expose] def section3_neumann_form_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0), 0 < β → β < 1 →
  ∀ (γ₀ R c₁ c₂ : ℝ), 0 < γ₀ → 0 < R → 0 < c₁ → 0 < c₂ →
  ∃ ν K : ℝ, 0 < ν ∧ 0 < K ∧
  ∀ (γ ε : ℝ), γ₀ ≤ γ → 0 < ε →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    section3_graph_geometry R c₁ c₂ h →
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R →
  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W)),
    (∀ i, section3HolderNorm β (Metric.ball 0 R) (g i) < (∞ : ℝ≥0∞)) →
    section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u →
  ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
    let r := section3Scale ε ξ
    ‖ξ‖ + 2 * r ≤ R →
    let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      Q.symm (WithLp.toLp 2 (ξ + r • (Q z).fst, (ε / r) * (Q z).snd))
    let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      section4FlatteningMap ε (h 0) (h 1) a Q (T z)
    let P : Set (EuclideanSpace ℝ (Fin n)) := {z | ‖(Q z).fst‖ < 2 ∧ |(Q z).snd| < r}
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z => u.val.fst (Ψ z)
    let Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) (u.val.snd (Ψ z))
    let D : ℝ≥0∞ := ∑ i : Fin 2,
      (section3SupNorm (Metric.ball 0 2) (fun z' => g i (ξ + r • z')) +
        section3HolderSeminorm β (Metric.ball 0 2) (fun z' => g i (ξ + r • z')))
    ∃ (A : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (B b F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (c f : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ Pₒ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)),
        (Pₒ : Set (EuclideanSpace ℝ (Fin n))) = P →
        Sobolev.has_weak_gradient_on Pₒ w Dw ∧
        MemLp w 2 (volume.restrict P) ∧ MemLp Dw 2 (volume.restrict P)) ∧
      ContinuousOn A P ∧ ContinuousOn B P ∧ ContinuousOn F P ∧
      AEStronglyMeasurable b (volume.restrict P) ∧
      AEStronglyMeasurable c (volume.restrict P) ∧
      AEStronglyMeasurable f (volume.restrict P) ∧
      (∀ z ∈ P, ‖A z‖ ≤ K ∧ ∀ v, ν * ‖v‖ ^ 2 ≤ inner ℝ (A z v) v) ∧
      (∀ z ∈ P, ‖B z‖ ≤ K ∧ ‖b z‖ ≤ K ∧ |c z| ≤ K) ∧
      (∀ z ∈ P, ∀ y ∈ P, ‖A z - A y‖ ≤ K * ‖z - y‖ ∧ ‖B z - B y‖ ≤ K * ‖z - y‖) ∧
      (∀ z ∈ P, ENNReal.ofReal ‖F z‖ ≤ ENNReal.ofReal K * D ∧
        ENNReal.ofReal |f z| ≤ ENNReal.ofReal K * D) ∧
      (∀ z ∈ P, ∀ y ∈ P, z ≠ y →
        ENNReal.ofReal (‖F z - F y‖ / dist z y ^ (β : ℝ)) ≤ ENNReal.ofReal K * D) ∧
      ∀ ζ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ → HasCompactSupport ζ →
        tsupport ζ ⊆ {z | ‖(Q z).fst‖ < 2} →
        ∫ z in P, (fderiv ℝ ζ z) (A z (Dw z) + w z • B z - F z) =
          ∫ z in P, (inner ℝ (b z) (Dw z) + c z * w z - f z) * ζ z

end PaperFormalization.Internal
