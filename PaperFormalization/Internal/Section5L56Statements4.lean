module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section5QuadraticGap
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5AffineCoefficients
public import PaperFormalization.Frozen.C11Boundary
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Internal.Section4BoundsGeometry
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Connected.Basic
public import PaperFormalization.Internal.Section5L56Statements
public import PaperFormalization.Internal.Section5L56Statements2

/-! # Lemma 5.6: statements of the intermediate steps (part 4)

Proof-free statements of the intermediate steps of the proof of Lemma 5.6. The forcing-package and
reduction statements carry the premise `(∀ i, 0 < k i) →`. Definitions only; nothing here asserts any
statement. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- C¹,β regularity of the face datum `t ↦ vM (a + Q.symm (t, c + h t))` of a function that is C¹ with
bounded β-Hölder derivative inside `D`, continuous up to the face, given the upper collar. -/
def section5_l56_face_datum_c1_statement : Prop :=
  ∀ (n : ℕ) (R : ℝ) (β : ℝ≥0) (Mh : ℝ), 0 < R → 0 < β → β ≤ 1 → 0 ≤ Mh →
  ∃ Λ : ℝ, 0 ≤ Λ ∧
  ∀ (D : Set (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (c : ℝ) (hf : Section4.section4C2Graph (n - 1) R),
  IsOpen D →
  (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, ‖fderiv ℝ hf.val t‖ ≤ Mh) →
  (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, ‖fderiv ℝ (fderiv ℝ hf.val) t‖ ≤ Mh) →
  let p : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) :=
    fun t => a + Q.symm (WithLp.toLp 2 (t, c + hf.val t))
  (∀ t₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
    ∃ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧ ∃ ρ : ℝ, 0 < ρ ∧
      Metric.ball t₀ ρ ⊆ Metric.ball 0 R ∧
      ∀ t ∈ Metric.ball t₀ ρ, ∀ s : ℝ, 0 < s → s < ρ → p t + s • ν ∈ D) →
  ∀ (v vM : EuclideanSpace ℝ (Fin n) → ℝ) (L K₀ : ℝ), 0 ≤ L →
  ContDiffOn ℝ 1 v D → (∀ x ∈ D, vM x = v x) → ContinuousOn vM (closure D) →
  Section3.section3SupNorm D (fderiv ℝ v) + Section3.section3HolderSeminorm β D (fderiv ℝ v) ≤
    ENNReal.ofReal L →
  (∀ x ∈ D, |vM x| ≤ K₀) →
  ContDiffOn ℝ 1 (fun t => vM (p t)) (Metric.ball 0 R) ∧
  (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, |vM (p t)| ≤ K₀) ∧
  Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ (fun t => vM (p t))) +
    Section3.section3HolderSeminorm β (Metric.ball 0 R) (fderiv ℝ (fun t => vM (p t))) ≤
      ENNReal.ofReal (Λ * L)

/-- On each graph face the frozen inclusion trace `Tminus um` agrees a.e. with the continuous
inclusion representative read through the face chart. -/
def section5_l56_face_trace_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (ε : ℝ) (hε : 0 < ε)
    (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))
    (vM : EuclideanSpace ℝ (Fin n) → ℝ),
  (∀ i, ContinuousOn vM (closure (D i : Set (EuclideanSpace ℝ (Fin n))))) →
  vM =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)]
    (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  ∀ (R : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  (∀ i, ContinuousOn (h i) (Metric.ball 0 R)) →
  (∀ i, Section3.section3Graph a Q ε R h i ⊆ frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) →
  let Vminus : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let phase := Internal.section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩
  let um : ↥(Sobolev.h1_subspace Vminus) := ⟨u.val.snd, u.property.2⟩
  let Tminus := Section2.boundary_trace n hn Vminus phase.2.1 phase.2.2
  ∀ i, ∀ᵐ x ∂((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (Section3.section3Graph a Q ε R h i)),
    vM (a + Q.symm (WithLp.toLp 2 ((Q (x - a)).fst,
      (if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst))) = Tminus um x

/-- Full-ball reduced package (no restriction, no division by μ): the Section 4 vertical average and its weak
gradient are an H¹(ball R) element solving the reduced equation with forcing `G₁ + G₂`. -/
def section5_l56_reduced_ball_package_statement : Prop :=
  ∀ (d : ℕ) (R ε μ γ : ℝ) (hR : 0 < R) (hε : 0 < ε) (hμ : 0 < μ) (hγ : 0 < γ)
    (B' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hB' : (B' : Set (EuclideanSpace ℝ (Fin d))) = Metric.ball 0 R)
    (b : EuclideanSpace ℝ (Fin d) → ℝ)
    (Db F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G₁ G₂ : EuclideanSpace ℝ (Fin d) → ℝ),
  MemLp b 2 (volume.restrict (B' : Set (EuclideanSpace ℝ (Fin d)))) →
  MemLp Db 2 (volume.restrict (B' : Set (EuclideanSpace ℝ (Fin d)))) →
  Sobolev.has_weak_gradient_on B' b Db →
  MemLp F 2 (volume.restrict (B' : Set (EuclideanSpace ℝ (Fin d)))) →
  MemLp G₁ 2 (volume.restrict (B' : Set (EuclideanSpace ℝ (Fin d)))) →
  LocallyIntegrableOn G₂ (B' : Set (EuclideanSpace ℝ (Fin d))) volume →
  (∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ (B' : Set (EuclideanSpace ℝ (Fin d))) →
    Integrable (fun t => (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • Db t - F t))
      (volume.restrict (B' : Set (EuclideanSpace ℝ (Fin d)))) ∧
    Integrable (fun t => (2 * γ⁻¹ * b t + G₁ t + G₂ t) * ψ t)
      (volume.restrict (B' : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (∫ t, (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • Db t - F t)
       ∂volume.restrict (B' : Set (EuclideanSpace ℝ (Fin d)))) +
    (∫ t, (2 * γ⁻¹ * b t + G₁ t + G₂ t) * ψ t
       ∂volume.restrict (B' : Set (EuclideanSpace ℝ (Fin d)))) = 0) →
  let ball : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  ∃ vbar : ↥(Sobolev.h1_subspace ball),
    ((vbar.val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)] b) ∧
    ((vbar.val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)] Db) ∧
    Section5.section5_is_reduced_solution ball ε μ γ hε hμ hγ vbar F (fun t => G₁ t + G₂ t)

/-- ENNReal arithmetic for the `G̃₁` bound: an `O(|t|²)` correction is absorbed with the extra `|t|²`. -/
def section5_l56_tilde_forcing_arith_statement : Prop :=
  ∀ (C₄ C₆ C ε bt Gone X tn : ℝ) (Ed : ℝ≥0∞), 0 ≤ C₄ → 0 ≤ C₆ → 0 ≤ ε → 0 ≤ tn → C₄ + C₆ ≤ C →
  ENNReal.ofReal |Gone| ≤ ENNReal.ofReal C₄ *
    (ENNReal.ofReal ε * Ed + ENNReal.ofReal (tn ^ 2 * |bt|)) →
  |X| ≤ C₆ * tn ^ 2 →
  ENNReal.ofReal |Gone + X| ≤ ENNReal.ofReal C *
    (ENNReal.ofReal ε * Ed + ENNReal.ofReal (tn ^ 2 * |bt|) + ENNReal.ofReal (tn ^ 2))

/-- The normalized Lemma 5.6 is the physical one at μ = 1 (`one_mul`, proof irrelevance). -/
def section5_l56_normalized_of_physical_statement : Prop :=
  section5_physical_reduction_statement → section5_normalized_reduction_statement

/-- Face data: the inclusion representative read through the two face charts is C¹ on `ball 0 R₀` with
β-Hölder derivative, bounded by the inclusion bound of Lemma 5.5, with the face value bounded by the sup bound. -/
def section5_l56_face_data_statement : Prop :=
  ∀ (n : ℕ) (σ β : ℝ≥0) (R₀ : ℝ) (M : Fin 2 → ℝ),
  0 < R₀ → 0 < β → β ≤ σ → σ < 1 → (∀ i, 0 ≤ M i) →
  ∃ Λ : ℝ, 0 ≤ Λ ∧
  ∀ (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_domain : ∀ i, IsConnected (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_c2σ : ∀ i, ∀ x ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (B i : Set (EuclideanSpace ℝ (Fin n))) ↔ q.val y < z))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (hnorms : ∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hfaces : ∀ i, Section3.section3Graph 0 Q 0 R₀ (fun i => (h i).val) i ⊆
      frontier (B i : Set (EuclideanSpace ℝ (Fin n))))
    (ε : ℝ) (hε : 0 < ε)
    (a : EuclideanSpace ℝ (Fin n)) (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hplacement : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) '' (B i : Set (EuclideanSpace ℝ (Fin n))))
    (vMinus vM : EuclideanSpace ℝ (Fin n) → ℝ) (L : Fin 2 → ℝ) (K₀ : ℝ),
  (∀ i, 0 ≤ L i) →
  (∀ i, ContDiffOn ℝ 1 vMinus (D i : Set (EuclideanSpace ℝ (Fin n)))) →
  (∀ i, Section3.section3SupNorm (D i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vMinus) +
    Section3.section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vMinus) ≤
      ENNReal.ofReal (L i)) →
  (∀ i, ContinuousOn vM (closure (D i : Set (EuclideanSpace ℝ (Fin n))))) →
  vM =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)] vMinus →
  (∀ i, ∀ x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))), |vM x| ≤ K₀) →
  let g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t =>
    vM (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))
  (∀ i, ContDiffOn ℝ 1 (g i) (Metric.ball 0 R₀)) ∧
  (∀ i, DifferentiableAt ℝ (g i) 0) ∧
  (∀ i, Section3.section3HolderNorm β (Metric.ball 0 R₀) (g i) < ⊤) ∧
  (∀ i, Section3.section3HolderSeminorm β (Metric.ball 0 R₀) (fderiv ℝ (g i)) < ⊤) ∧
  (∀ i, |g i 0| ≤ K₀) ∧
  (∀ i, Section3.section3SupNorm (Metric.ball 0 R₀) (fderiv ℝ (g i)) +
    Section3.section3HolderSeminorm β (Metric.ball 0 R₀) (fderiv ℝ (g i)) ≤ ENNReal.ofReal (Λ * L i))

end PaperFormalization.Internal

end
