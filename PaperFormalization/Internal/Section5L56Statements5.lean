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
public import PaperFormalization.Internal.Section5L56Statements3
public import PaperFormalization.Internal.Section5L56Statements4
public import PaperFormalization.Internal.Section5UHStatementsFinal
public import PaperFormalization.Internal.Section5UHStatementsFinalInside

/-! # Lemma 5.6: statements of the intermediate steps (part 5)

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

/-- Local package: the gap chart `W` of the explicit dimensional reduction, the global-to-local
restriction, the affine subtraction and the congruence of the local Robin predicate give `w = u₊ − ℓ` solving the local Robin problem with the corrected datum, and the
Section 4 block for `(gNew, w)` with the explicit constant `section4BoundsConstant γ M`. -/
def section5_l56_local_package_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (hγ : 0 < γ) (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (R₀ : ℝ) (hR₀ : 0 < R₀) (σ : ℝ≥0) (hσ : 0 < σ) (hσ_lt : σ < 1)
    (ε : ℝ) (hε : 0 < ε) (μ c₁ c₂ : ℝ) (hμ : 0 < μ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (hgraphs : Section3.section3_graph_geometry R₀ c₁ c₂ (fun i => (h i).val))
    (hnorms : ∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u →
  Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ ⊆
    (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) →
  (∀ i, Section3.section3Graph a Q ε R₀ (fun i => (h i).val) i ⊆
    frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) →
  ∀ (vM : EuclideanSpace ℝ (Fin n) → ℝ),
  (∀ i, ContinuousOn vM (closure (D i : Set (EuclideanSpace ℝ (Fin n))))) →
  vM =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)]
    (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    g i t = vM (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))) →
  ∀ (A bₙ : ℝ) (b : EuclideanSpace ℝ (Fin (n - 1))),
  let gNew : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t => g i t - A - inner ℝ b t -
      bₙ * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
      γ * ((if i = 0 then -inner ℝ b (gradient (h i).val t) + bₙ
        else inner ℝ b (gradient (h i).val t) - bₙ) /
        Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2))
  ∃ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ ∧
    ∃ w : ↥(Sobolev.h1_subspace W),
      (∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
        w.val.fst x = u.val.fst.fst x - (A + inner ℝ b (Q (x - a)).fst + bₙ * (Q (x - a)).snd)) ∧
      Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R₀ γ (fun i => (h i).val) gNew w ∧
      section5_l56_s4_block n hn W hb hl a Q ε R₀ γ μ (Internal.section4BoundsConstant γ M) h gNew w

/-- Forcing package: from the Section 4 block for `(gNew, w)` with constant `C₄` and the forcing bounds of
`section5_affine_forcing_bounds` with constant `C₆`, the physical Lemma 5.6 tail holds for every
`C ≥ C₄ + C₆` (vertical average from the full-ball reduced package, the G̃ split, the four bounds via
the ENNReal absorption lemma). -/
def section5_l56_forcing_package_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R₀ γ μ : ℝ) (hε : 0 < ε) (hR₀ : 0 < R₀) (hγ : 0 < γ) (hμ : 0 < μ)
    (β : ℝ≥0) (C₄ C₆ : ℝ) (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀) (k : Fin 2 → ℝ)
    (g gNew : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (w : ↥(Sobolev.h1_subspace W)),
  0 ≤ C₄ → 0 ≤ C₆ → (∀ i, 0 < k i) →
  (∀ i, ContinuousOn (g i) (Metric.ball 0 R₀)) →
  section5_l56_s4_block n hn W hb hl a Q ε R₀ γ μ C₄ h gNew w →
  (let s : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t => Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)
   let G₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => -γ⁻¹ * s 0 t * gNew 0 t - γ⁻¹ * s 1 t * gNew 1 t
   let Gcrit : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => -γ⁻¹ * (g 0 t - g 0 0 + g 1 t - g 1 0)
   ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    (μ * γ ≠ 1 → |G₂ t| ≤ C₆ * ‖t‖ ^ (1 + (β : ℝ))) ∧
    (μ * γ = 1 → |Gcrit t| ≤ C₆ * (1 / k 0 + 1 / k 1) * ‖t‖ ∧
      |G₂ t - Gcrit t| ≤ C₆ * ‖t‖ ^ 2)) →
  ∀ C : ℝ, C₄ + C₆ ≤ C →
  section5_l56_tail n hn W hb hl a Q ε R₀ γ μ C hε hμ hγ β h k g gNew w

/-- Regularity of the face datum from the extension of the derivative field. -/
def section5_l56_face_datum_c1_of_statement : Prop :=
  section5_l56_derivative_extension_statement → section5_l56_face_datum_c1_statement

/-- Face data from the upper collar and the regularity of the face datum. -/
def section5_l56_face_data_of_statement : Prop :=
  section5_l56_face_collar_statement → section5_l56_face_datum_c1_statement →
    section5_l56_face_data_statement

/-- Local package from the congruence of the local Robin predicate. -/
def section5_l56_local_package_of_statement : Prop :=
  section5_l56_local_robin_congr_statement → section5_l56_local_package_statement

/-- Forcing package from the full-ball reduced package and the ENNReal absorption lemma. -/
def section5_l56_forcing_package_of_statement : Prop :=
  section5_l56_reduced_ball_package_statement → section5_l56_tilde_forcing_arith_statement →
    section5_l56_forcing_package_statement

/-- Physical Lemma 5.6 from the intermediate steps, the uniform Hölder estimate (Lemma 5.5) and the
Section 2 inclusion-regularity theorem. The proof also uses the proved lemmas
`section5_affine_forcing_bounds` and `section5_c2_bounds` directly. -/
def section5_physical_reduction_of_nodes_statement : Prop :=
  section5_l56_inclusion_rep_statement →
  section5_l56_face_data_statement →
  section5_l56_face_trace_statement →
  section5_l56_local_package_statement →
  section5_l56_forcing_package_statement →
  section5_uniform_holder_statement →
  section2_inclusion_holder_statement →
  section5_physical_reduction_statement

/-- Physical Lemma 5.6 from its two inputs (the uniform Hölder estimate and the Section 2
inclusion-regularity theorem). -/
def section5_physical_reduction_of_inputs_statement : Prop :=
  section5_uniform_holder_statement → section2_inclusion_holder_statement →
    section5_physical_reduction_statement

/-- Normalized Lemma 5.6 from the same two inputs (the physical one at `μ = 1`). -/
def section5_normalized_reduction_of_inputs_statement : Prop :=
  section5_uniform_holder_statement → section2_inclusion_holder_statement →
    section5_normalized_reduction_statement

end PaperFormalization.Internal

end
