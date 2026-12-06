module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.H1Membership
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section3AverageL2
public import PaperFormalization.Frozen.Section3Mean
public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3DatumPatch
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section5QuadraticGap
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5WeightedNorm
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Frozen.Section5AffineCoefficients
public import PaperFormalization.Frozen.Section5H10
public import PaperFormalization.Frozen.C11Boundary
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Internal.Section2SepRegularityStatement
public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Connected.Basic
public import PaperFormalization.Internal.Section5L56Statements
public import PaperFormalization.Internal.Section5MainStatements3

/-! # Theorems 1.1 / 1.5: statements of the intermediate steps (part 4)

Proof-free statements of the intermediate steps of the proofs of Theorems 1.1 and 1.5, together with
the reflection-invariance lemma `inclusion_reflection_invariant_statement`. The statements of Lemma 5.5,
the Section 2 inclusion-regularity theorem, Proposition 5.1 and Lemma 5.6 are imported rather than
restated. Definitions only; nothing here asserts any statement. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The frozen Lemma 5.6 (physical) type with its tail after the local solution `w` replaced by
`l56_package`. -/
def section5_physical_reduction_package_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n)
    (σ : ℝ≥0) (hσ : 0 < σ) (hσ_lt : σ < 1)
    (μ R₀ k₀ c₁ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀)
    (hk₀ : 0 < k₀) (hc₁ : 0 < c₁)
    (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_bounded : ∀ i, Bornology.IsBounded (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_domain : ∀ i, IsConnected (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_c2σ : ∀ i, ∀ x ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (B i : Set (EuclideanSpace ℝ (Fin n))) ↔ q.val y < z))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_domain : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_c11 : Geometry.has_c11_boundary Ω)
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω),
  ∀ (γ : ℝ) (hγ : 0 < γ),
  ∃ β : ℝ≥0, 0 < β ∧ β ≤ σ ∧
  ∀ (Aφ : ℝ), 0 ≤ Aφ → ∃ C : ℝ, 0 < C ∧
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (c₂ : ℝ) (hc₂ : 0 < c₂)
    (hgraphs : Section3.section3_graph_geometry R₀ c₁ c₂ (fun i => (h i).val))
    (hnorms : ∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hquadratic : section5_quadratic_gap hR₀ μ hμ σ hσ hσ_lt h)
    (hcontact : closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0})
    (hfaces : ∀ i, Section3.section3Graph 0 Q 0 R₀ (fun i => (h i).val) i ⊆
      frontier (B i : Set (EuclideanSpace ℝ (Fin n))))
    (ε : ℝ) (hε : 0 < ε)
    (a : EuclideanSpace ℝ (Fin n)) (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hplacement : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) '' (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hclearance_one : ∃ ρ : ℝ, 1 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y),
  let U : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
  ∀ (hgap_chart : Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ ⊆ U)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i) (hk_lower : ∀ i, k₀ ≤ k i),
  let SΩ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
    (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  ∀ (φ : Lp ℝ 2 SΩ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : f =ᵐ[SΩ] (φ : EuclideanSpace ℝ (Fin n) → ℝ))
    (hf_c11 : ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ O ∧
      ContDiffOn ℝ 1 f O ∧ ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ f) O)
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u →
  Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f = ENNReal.ofReal Aφ →
  let Vminus : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let phase := Internal.section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩
  let um : ↥(Sobolev.h1_subspace Vminus) := ⟨u.val.snd, u.property.2⟩
  let Tminus := Section2.boundary_trace n hn Vminus phase.2.1 phase.2.2
  ∃ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hg : ∀ i, DifferentiableAt ℝ (g i) 0),
    (∀ i, ContDiffOn ℝ 1 (g i) (Metric.ball 0 R₀) ∧
      Section3.section3HolderNorm β (Metric.ball 0 R₀) (g i) < ⊤ ∧
      Section3.section3HolderSeminorm β (Metric.ball 0 R₀) (fderiv ℝ (g i)) < ⊤) ∧
    (∀ i, ∀ᵐ x ∂((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (Section3.section3Graph a Q ε R₀ (fun i => (h i).val) i)),
      g i (Q (x - a)).fst = Tminus um x) ∧
    let coeff := section5AffineCoefficients ε μ γ hε hμ hγ g hg
    let A := coeff.1
    let bTang := coeff.2.1
    let bNormal := coeff.2.2
    let gNew : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t => g i t - A - inner ℝ bTang t -
      bNormal * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
      γ * ((if i = 0 then -inner ℝ bTang (gradient (h i).val t) + bNormal
        else inner ℝ bTang (gradient (h i).val t) - bNormal) /
        Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2))
    ∃ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
      (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ ∧
    ∃ w : ↥(Sobolev.h1_subspace W),
      (∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
        w.val.fst x = u.val.fst.fst x -
          (A + inner ℝ bTang (Q (x - a)).fst + bNormal * (Q (x - a)).snd)) ∧
      Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R₀ γ
        (fun i => (h i).val) gNew w ∧
    l56_package n hn R₀ μ γ ε β C hμ hγ hε a Q h W w k

/-- Lemma 5.6 ⇒ its package form (projection of conjuncts; no analysis). -/
def l56_package_of_reduction_statement : Prop :=
  section5_physical_reduction_statement → section5_physical_reduction_package_statement

/-- The Lemma 5.6 face datum `g` equals the inclusion representative on the face, everywhere on
`ball 0 R₀`, and inherits the inclusion gradient bound as a Lipschitz bound (paths just inside `Dᵢ`,
sidedness at every face point from the `C^{2,σ}` charts). Input-free. -/
def inclusion_face_datum_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (σ : ℝ≥0) (hσ : 0 < σ) (hσ_lt : σ < 1) (R₀ c₁ : ℝ) (hR₀ : 0 < R₀) (hc₁ : 0 < c₁)
    (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_bounded : ∀ i, Bornology.IsBounded (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_c2σ : ∀ i, ∀ x ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (B i : Set (EuclideanSpace ℝ (Fin n))) ↔ q.val y < z))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀) (c₂ : ℝ) (hc₂ : 0 < c₂)
    (hgraphs : Section3.section3_graph_geometry R₀ c₁ c₂ (fun i => (h i).val))
    (hnorms : ∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hfaces : ∀ i, Section3.section3Graph 0 Q 0 R₀ (fun i => (h i).val) i ⊆
      frontier (B i : Set (EuclideanSpace ℝ (Fin n))))
    (ε : ℝ) (hε : 0 < ε)
    (a : EuclideanSpace ℝ (Fin n)) (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hplacement : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) '' (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y),
  let U : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
  Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ ⊆ U →
  ∀ (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))) (vM : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ), 0 ≤ L →
  vM =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)] (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ i, ContinuousOn vM (closure (D i : Set (EuclideanSpace ℝ (Fin n))))) →
  (∀ i, ContDiffOn ℝ 1 vM (D i : Set (EuclideanSpace ℝ (Fin n)))) →
  (∀ i, Section3.section3SupNorm (D i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vM) ≤ ENNReal.ofReal L) →
  let Vminus : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let phase := Internal.section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩
  let um : ↥(Sobolev.h1_subspace Vminus) := ⟨u.val.snd, u.property.2⟩
  let Tminus := Section2.boundary_trace n hn Vminus phase.2.1 phase.2.2
  ∀ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
  (∀ i, ContinuousOn (g i) (Metric.ball 0 R₀)) →
  (∀ i, ∀ᵐ x ∂((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (Section3.section3Graph a Q ε R₀ (fun i => (h i).val) i)),
    g i (Q (x - a)).fst = Tminus um x) →
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    g i t = vM (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))) ∧
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      |g i t - g i t'| ≤ (1 + M 0 + M 1) * L * ‖t - t'‖)

/-- The Lemma 5.6 affine coefficients and normalized datum: `gNew(0) = 0`, coefficient bounds and
a Lipschitz / θ-Hölder bound for `gNew` (C after γ; depends on `|μγ − 1|⁻¹` off resonance). Input-free. -/
def affine_datum_lipschitz_statement : Prop :=
  ∀ (d : ℕ) (R₀ μ γ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ) (hμ : 0 < μ) (hγ : 0 < γ),
  0 < R₀ → θ ≤ 1 → (∀ i, 0 ≤ M i) →
  ∃ C : ℝ, 0 < C ∧ ∀ (ε L : ℝ) (hε : 0 < ε), 0 ≤ L →
  ∀ (h : Fin 2 → Section4.section4C2Graph d R₀) (g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : ∀ i, DifferentiableAt ℝ (g i) 0),
  (∀ i, (h i).val 0 = 0 ∧ HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0) →
  (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀, |g i t| ≤ 1) →
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀, ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
    |g i t - g i t'| ≤ L * ‖t - t'‖) →
  let coeff := section5AffineCoefficients ε μ γ hε hμ hγ g hg
  let A := coeff.1
  let bTang := coeff.2.1
  let bNormal := coeff.2.2
  let gNew : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := fun i t => g i t - A - inner ℝ bTang t -
    bNormal * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
    γ * ((if i = 0 then -inner ℝ bTang (gradient (h i).val t) + bNormal
      else inner ℝ bTang (gradient (h i).val t) - bNormal) /
      Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2))
  (∀ i, gNew i 0 = 0) ∧ |A| ≤ 1 ∧ ‖bTang‖ ≤ C * L ∧ |bNormal| ≤ C ∧
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀, ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
    |gNew i t - gNew i t'| ≤ C * (L + 1) * ‖t - t'‖) ∧
  (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R₀) (gNew i) ≤ ENNReal.ofReal (C * (L + 1)))

end PaperFormalization.Internal

end
