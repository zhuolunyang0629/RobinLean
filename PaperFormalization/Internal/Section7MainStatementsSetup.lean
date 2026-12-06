module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.C11Boundary
public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2HhalfBoundary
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
public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import PaperFormalization.Internal.Section5MainStatements5
public import PaperFormalization.Internal.Section7MainStatementsIF
public import PaperFormalization.Internal.Section7MainStatementsHelpers
public import PaperFormalization.Internal.Section7MainStatementsPkg
public import PaperFormalization.Internal.Section7MainStatementsGeo
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Connected.Basic

/-! # Theorem 1.2: statements of intermediate claims (Section7MainStatementsSetup)

Step 1: the setup core, the setup step (bounds layer), rescaling.

Proof-free statements of the intermediate claims in the proof of Theorem 1.2.
Definitions only; nothing here asserts any statement. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The setup core. Lemma 5.6 (full conclusion, incl. the critical `G̃₂` identity), Lemma 5.5 (general clause,
`C^{1,β}` of the inclusion representative), the Section 2 inclusion Hölder estimate (`section2_inclusion_holder_statement`), the face-datum identification, the affine-coefficient statement and Lemma 7.3 (through the pointwise sign bound) for the unit
configuration at `R₀ = 1/2`: local solution, `C¹` representative `V = v − ⟨bT,·⟩` on the gap chart (A = bN = 0
because `gᵢ(0) = 0`), normalized datum bounds, and the package with the linear part `s = ∇g₀(0) + ∇g₁(0)` kept
(critical) / `s = 0` (supercritical); `bT₁ ≤ 0` from `∂₁gᵢ(0) ≥ 1/(1+kᵢγ)`. -/
def t7_setup_core_statement : Prop :=
  section5_physical_reduction_statement → section5_uniform_holder_statement →
  section2_inclusion_holder_statement → linear_lower_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (hγ : 0 < γ), 1 ≤ γ → ∀ (k : Fin 2 → ℝ), (∀ i, 0 < k i) →
  ∃ (β : ℝ≥0) (K ε₁ : ℝ), 0 < β ∧ (β : ℝ) ≤ 1 ∧ 0 ≤ K ∧ 0 < ε₁ ∧
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) (h : Fin 2 → Section4.section4C2Graph (n - 1) (1 / 2)),
  t7_frame n hn Q → t7_graphs n (1 / 2) h →
  ∀ (ε : ℝ) (hε : 0 < ε) (u : ↥(Sobolev.piecewise_h1_subspace (t7Ω n) (t7D n hn ε 0) (t7D n hn ε 1))),
  ε < ε₁ → t7Sol n hn γ k ε u →
  ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 v (t7U n hn ε) →
    v =ᵐ[volume.restrict (t7U n hn ε)] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  ∃ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W) (w : ↥(Sobolev.h1_subspace W))
    (gN : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ) (bT s : EuclideanSpace ℝ (Fin (n - 1))),
    (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ 0 Q ε (1 / 2) (fun i => (h i).val) 0 (1 / 2) ∧
    Section3.section3_is_local_robin_solution n hn W hb hl 0 Q ε (1 / 2) γ (fun i => (h i).val) gN w ∧
    ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) ∧
    V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) ∧
    (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), v x = V x + inner ℝ bT (Q x).fst) ∧
    ‖bT‖ ≤ K ∧ ‖s‖ ≤ K ∧ (∀ i, gN i 0 = 0) ∧
    (∀ i, Section3.section3HolderNorm (1 / 2 : ℝ≥0) (Metric.ball 0 (1 / 2)) (gN i) ≤ ENNReal.ofReal K) ∧
    t7_l56_package n hn (1 / 2) 1 γ ε β K zero_lt_one hγ hε 0 Q h W w s ∧
    (γ = 1 → bT = 0 ∧ (∑ i, 1 / (1 + k i)) ≤ s (t7j1 n hn)) ∧
    (1 < γ → s = 0 ∧ bT (t7j1 n hn) ≤ 0)

def t7_setup_core_of_nodes_statement : Prop :=
  t7_geometry_statement → t7_face_datum_statement → t7_setup_core_statement

/-- The setup step (Step 1 output). The preliminary estimate via `section5_tg_grad_start` (Theorem 3.1) and
`section5_vertical_derivative_bound` (GT 8.11), then (FG_bound_2) for the restricted reduced function on
`ball 0 R`, the continuous representative `V` of `vbar`, the fibre link (a gap point over `t` where `v = V + ⟨b,t⟩`)
and the Step-3 sign from the pointwise sign bound. -/
def t7_setup_statement : Prop :=
  section5_physical_reduction_statement → section5_uniform_holder_statement →
  section2_inclusion_holder_statement → section3_local_estimates_statement →
  Internal.section5_a01_gt811_smooth_statement → linear_lower_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (hγ : 0 < γ), 1 ≤ γ → ∀ (k : Fin 2 → ℝ), (∀ i, 0 < k i) →
  ∃ (R C β ε₁ : ℝ), 0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < β ∧ β ≤ 1 ∧ 0 < ε₁ ∧
  ∀ (ε : ℝ) (hε : 0 < ε) (u : ↥(Sobolev.piecewise_h1_subspace (t7Ω n) (t7D n hn ε 0) (t7D n hn ε 1))),
  ε < ε₁ → t7Sol n hn γ k ε u →
  ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 v (t7U n hn ε) →
    v =ᵐ[volume.restrict (t7U n hn ε)] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  ∃ (V : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (s b : EuclideanSpace ℝ (Fin (n - 1))),
    t7_reduced_pkg n hn R ε γ C β 1 s b V hε hγ ∧ ‖b‖ ≤ C ∧ ‖s‖ ≤ C ∧
    (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, ∃ z : ℝ, |z| < ε / 2 + t7hgr ‖t‖ ∧
      v (t7Lift n t z) = V t + inner ℝ b t) ∧
    (γ = 1 → b = 0 ∧ (∑ i, 1 / (1 + k i)) ≤ s (t7j1 n hn)) ∧
    (1 < γ → s = 0 ∧ b (t7j1 n hn) ≤ 0)

def t7_setup_of_core_statement : Prop :=
  t7_geometry_statement → t7_setup_core_statement → t7_pointwise_linear_statement → t7_setup_statement

/-- Rescaling. Reduced package on `ball 0 R` ⇒ on `ball 0 1` with `ε/R²`, `V(R·)`
(`section5_dilation_reduced_solution`). -/
def t7_rescale_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (R ε γ C β κ : ℝ) (s b : EuclideanSpace ℝ (Fin (n - 1))) (V : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hε : 0 < ε) (hγ : 0 < γ) (hεR : 0 < ε / R ^ 2),
  t7_reduced_pkg n hn R ε γ C β κ s b V hε hγ →
  t7_reduced_pkg n hn 1 (ε / R ^ 2) γ (C * (1 + R) ^ 3) β (R * κ) (R • s) (R • b)
    (fun σ => V (R • σ)) hεR hγ

end PaperFormalization.Internal

end
