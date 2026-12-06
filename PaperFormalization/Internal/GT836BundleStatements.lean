module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.Section2C1BetaBoundaryCharacter
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Internal.Section2PhaseGeometry
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-! # GT 8.36: statements of the `C¹` test extension, composition, gluing, matrix local identity and complement chart propositions -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal.GT836Bundle

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev O (n : ℕ) := TopologicalSpace.Opens (E n)

/-- Extension of conormal tests from smooth to `C¹` tests. -/
def gt836_c1_test_extension_statement : Prop :=
  ∀ (n : ℕ) (W O : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))),
  MemLp G 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) →
  (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ (O : Set (EuclideanSpace ℝ (Fin n))) →
    μ K < ⊤ ∧ IntegrableOn q K μ) →
  (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ (O : Set (EuclideanSpace ℝ (Fin n))) →
    (∫ x, inner ℝ (G x) (gradient ψ x) ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ x, q x * ψ x ∂μ) →
  ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ (O : Set (EuclideanSpace ℝ (Fin n))) →
    (∫ x, inner ℝ (G x) (gradient ψ x) ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ x, q x * ψ x ∂μ

/-- The `C¹,β` quantity of a composition. -/
def gt836_c1beta_comp_statement : Prop :=
  ∀ (n : ℕ) (β : ℝ≥0), 0 < β →
  ∀ (S T : Set (E n)) (v : E n → ℝ) (χ : E n → E n) (L Nχ : ℝ),
  0 ≤ L → 0 ≤ Nχ →
  Set.MapsTo χ S T →
  (∀ x ∈ S, DifferentiableAt ℝ χ x) →
  LipschitzOnWith (Real.toNNReal L) χ S →
  (∀ x ∈ S, ‖fderiv ℝ χ x‖ ≤ L) →
  Section3.section3HolderSeminorm β S (fderiv ℝ χ) ≤ ENNReal.ofReal Nχ →
  ∀ (hvT : ∀ y ∈ T, DifferentiableAt ℝ v y) (hv : ∀ x ∈ S, DifferentiableAt ℝ (v ∘ χ) x),
  Section2.section2C1BetaNorm β S ⟨v ∘ χ, hv⟩ ≤
    ENNReal.ofReal (1 + L + L ^ (1 + (β : ℝ)) + Nχ) * Section2.section2C1BetaNorm β T ⟨v, hvT⟩

/-- Gluing of local `C¹` representatives. -/
def representatives_gluing_statement : Prop := ∀
    (n : ℕ) (I : Type) (U : O n) (W : I → O n)
    (f : E n → ℝ) (v : I → E n → ℝ),
  (∀ i, W i ≤ U) → (∀ x ∈ (U : Set (E n)), ∃ i, x ∈ (W i : Set (E n))) →
  (∀ i, ContDiffOn ℝ 1 (v i) (W i : Set (E n))) →
  (∀ i, v i =ᵐ[volume.restrict (W i : Set (E n))] f) →
  ∃ w : E n → ℝ, ContDiffOn ℝ 1 w (U : Set (E n)) ∧
    w =ᵐ[volume.restrict (U : Set (E n))] f ∧
    (∀ i, Set.EqOn w (v i) (W i : Set (E n)))

/-- The matrix local identity. -/
def section2_matrix_local_identity_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (γ : ℝ) (hγ : 0 < γ)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap γ hγ k hk φ u →
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  let g := Internal.section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
  let Tplus := boundary_trace n hn U g.1.1 g.1.2
  let Tminus := boundary_trace n hn V g.2.1 g.2.2
  let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
  ∀ (i : Fin 2) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ρ' : ℝ), ρ' < ρ →
  Metric.ball x₀ ρ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
  (∀ l : Fin 2, l ≠ i → Disjoint (Metric.ball x₀ ρ) (closure (D l : Set (EuclideanSpace ℝ (Fin n))))) →
  ∀ v : ↥(Sobolev.h1_subspace U),
  (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
    ((U : Set (EuclideanSpace ℝ (Fin n))) \ Metric.closedBall x₀ ρ')] 0 →
  (∫ x, inner ℝ (u.val.fst.snd x) (v.val.snd x) ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) =
    ∫ x, (-γ⁻¹ * (Tplus up x - Tminus um x)) * Tplus v x ∂σ (D i)

/-- Complement chart of a `C¹,β` boundary character. -/
def section2_complement_chart_statement : Prop :=
  ∀ (n : ℕ) (β : ℝ≥0) (r M : ℝ) (B W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)),
  Section2.section2_c1beta_boundary_character β r M B →
  x ∈ frontier (B : Set (EuclideanSpace ℝ (Fin n))) →
  (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x (2 * r) =
    Metric.ball x (2 * r) \ closure (B : Set (EuclideanSpace ℝ (Fin n))) →
  ∃ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    f 0 = 0 ∧ ContDiffOn ℝ 1 f (Metric.ball 0 r) ∧
    (Section3.section3SupNorm (Metric.ball 0 r) f +
      Section3.section3SupNorm (Metric.ball 0 r) (fderiv ℝ f) +
      Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ f) ≤ ENNReal.ofReal M) ∧
    ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r → |t| < r →
      (x + Q.symm (WithLp.toLp 2 (y, t)) ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔ f y < t)

end PaperFormalization.Internal.GT836Bundle
