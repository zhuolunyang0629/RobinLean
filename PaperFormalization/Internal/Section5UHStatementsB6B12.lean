module

public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Section 5 (Lemma 5.5): statements of the reflection, odd representative, contact sidedness, maximum principle and vertical affine datum

Proposition definitions (statements only). Proofs live in `Section5UHGraphReflection`, `Section5UHOddRepresentative`,
`Section5UHHarmonicMax`, `Section5UHContactSidedness*`, `Section5UHVerticalAffine*`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3 PaperFormalization.Section4

/-- Reflection (symmetric clause). symmetry of `U` forces both graphs to be even in `t_j`. -/
@[expose] def section5_graph_reflection_symmetry_statement : Prop :=
  ∀ (n : ℕ) (R ε : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n))),
  0 < R → 0 < ε →
  (∀ i, ContinuousOn (h i) (Metric.ball 0 R)) →
  (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, h 1 t ≤ h 0 t) →
  Section3.section3GapSet Set.univ a Q ε R h 0 R ⊆ U →
  (∀ i, Section3.section3Graph a Q ε R h i ∩ U = ∅) →
  ∀ j : Fin (n - 1),
  let refl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x =>
    a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))), (Q (x - a)).snd))
  (∀ x, x ∈ U ↔ refl x ∈ U) →
  ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
    h i (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = h i t

/-- Odd representative (symmetric clause). A continuous representative of an a.e.-odd function is odd everywhere on a
reflection-invariant open set (hence vanishes on the fixed hyperplane). -/
@[expose] def section5_odd_continuous_representative_statement : Prop :=
  ∀ (n : ℕ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (j : Fin (n - 1)) (S : Set (EuclideanSpace ℝ (Fin n))) (v w : EuclideanSpace ℝ (Fin n) → ℝ),
  let refl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x =>
    a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))), (Q (x - a)).snd))
  IsOpen S → (∀ x, x ∈ S ↔ refl x ∈ S) →
  ContinuousOn v S → v =ᵐ[volume.restrict S] w →
  (∀ᵐ x ∂volume.restrict S, w (refl x) = -w x) →
  ∀ x ∈ S, v (refl x) = -v x

/-- Contact sidedness (symmetric clause). Near the contact the
inclusions are exactly the strict epigraph/hypograph of the face graphs. -/
@[expose] def section5_contact_sidedness_statement : Prop := ∀
    (n : ℕ), 2 ≤ n → ∀ (β : ℝ≥0) (R₀ : ℝ) (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  0 < R₀ → (∀ i, Section2.section2_has_c1beta_boundary β (B i)) →
  ∃ r : ℝ, 0 < r ∧ r < R₀ ∧
    ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (c₁ c₂ : ℝ),
    0 < c₁ → 0 < c₂ → Section3.section3_graph_geometry R₀ c₁ c₂ h →
    closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0} →
    (∀ i, Section3.section3Graph 0 Q 0 R₀ h i ⊆ frontier (B i : Set (EuclideanSpace ℝ (Fin n)))) →
    ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r → |t| < r →
      (Q.symm (WithLp.toLp 2 (y, t)) ∈ (B 0 : Set (EuclideanSpace ℝ (Fin n))) ↔ h 0 y < t) ∧
      (Q.symm (WithLp.toLp 2 (y, t)) ∈ (B 1 : Set (EuclideanSpace ℝ (Fin n))) ↔ t < h 1 y)

/-- Classical weak maximum principle for harmonic functions continuous on the closure. -/
@[expose] def section5_harmonic_max_principle_statement : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (W : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ),
  IsOpen W → Bornology.IsBounded W →
  ContinuousOn f (closure W) → InnerProductSpace.HarmonicOnNhd f W →
  (∀ y ∈ frontier W, f y ≤ M) → ∀ x ∈ W, f x ≤ M

/-- Vertical affine subtraction (`b = 0`): normalized datum vanishing at the
contact, with a θ-Hölder bound uniform in γ ≥ γ₀ and ε. -/
@[expose] def section5_vertical_affine_datum_statement : Prop :=
  ∀ (d : ℕ) (R γ₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ), 0 < R → 0 < γ₀ → θ ≤ 1 → (∀ i, 0 ≤ M i) →
  ∃ C : ℝ, 0 < C ∧ ∀ (γ ε K : ℝ), γ₀ ≤ γ → 0 < ε → 0 ≤ K →
  ∀ (h : Fin 2 → Section4.section4C2Graph d R) (g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ),
  (∀ i, (h i).val 0 = 0 ∧ HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0) →
  (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K) →
  let A := (g 0 0 + g 1 0) / 2
  let bₙ := (g 0 0 - g 1 0) / (2 * γ + ε)
  let gNew : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := fun i t =>
    g i t - A - bₙ * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
      γ * ((if i = 0 then bₙ else -bₙ) / Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2))
  (∀ i, gNew i 0 = 0) ∧ |A| ≤ K ∧ γ * |bₙ| ≤ K ∧
  ∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R) (gNew i) ≤ ENNReal.ofReal (C * K)

end PaperFormalization.Internal
