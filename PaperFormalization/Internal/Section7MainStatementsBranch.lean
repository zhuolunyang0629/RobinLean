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
public import PaperFormalization.Internal.Section7MainStatementsUnit
public import PaperFormalization.Internal.Section7MainStatementsGeo
public import PaperFormalization.Internal.Section7MainStatementsSetup
public import PaperFormalization.Internal.Section7MainStatementsRadial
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

/-! # Theorem 1.2: statements of intermediate claims (Section7MainStatementsBranch)

Branch theorems at μ = 1 (supercritical, critical) and the assembly contracts (supercritical, critical and unit).

Proof-free statements of the intermediate claims in the proof of Theorem 1.2.
Definitions only; nothing here asserts any statement. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Supercritical branch (unit, γ > 1, small ε). -/
def t7_super_statement : Prop :=
  linear_lower_statement → section5_physical_reduction_statement → section5_uniform_holder_statement →
  section2_inclusion_holder_statement → section3_local_estimates_statement →
  Internal.section5_a01_gt811_smooth_statement → radial_ode_statement → radial_ode_bounds_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ), 1 < γ → ∀ (k : Fin 2 → ℝ), (∀ i, 0 < k i) →
  ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
  ∀ (ε : ℝ) (u : ↥(Sobolev.piecewise_h1_subspace (t7Ω n) (t7D n hn ε 0) (t7D n hn ε 1))),
  0 < ε → ε < ε₀ → t7Sol n hn γ k ε u →
  ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 v (t7U n hn ε) →
    v =ᵐ[volume.restrict (t7U n hn ε)] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  ENNReal.ofReal (1 / C * ε ^ ((t7alpha n γ - 1) / 2)) ≤
    Section3.section3SupNorm (t7narrow n hn ε (c * Real.sqrt ε)) (fderiv ℝ v)

/-- Critical branch (unit, γ = 1, small ε). -/
def t7_crit_statement : Prop :=
  linear_lower_statement → section5_physical_reduction_statement → section5_uniform_holder_statement →
  section2_inclusion_holder_statement → section3_local_estimates_statement →
  Internal.section5_a01_gt811_smooth_statement → critical_radial_ode_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (k : Fin 2 → ℝ), (∀ i, 0 < k i) →
  ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
  ∀ (ε : ℝ) (u : ↥(Sobolev.piecewise_h1_subspace (t7Ω n) (t7D n hn ε 0) (t7D n hn ε 1))),
  0 < ε → ε < ε₀ → t7Sol n hn 1 k ε u →
  ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 v (t7U n hn ε) →
    v =ᵐ[volume.restrict (t7U n hn ε)] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  ENNReal.ofReal (1 / C * |Real.log ε|) ≤
    Section3.section3SupNorm (t7narrow n hn ε (c * Real.sqrt ε)) (fderiv ℝ v)

/-- The supercritical assembly: the setup step → rescaling → the first-mode projection → the very weak integrated equation → the supercritical radial ODE → Steps 3–4 (supercritical case), extraction + fibre link + the path estimate. -/
def t7_super_of_nodes_statement : Prop :=
  t7_setup_statement → t7_rescale_statement → t7_first_mode_statement → t7_vw_to_int_statement →
  t7_ode_super_statement → t7_step34_super_statement → t7_path_statement →
  t7_pointwise_linear_statement → t7_super_statement

/-- The critical assembly: the setup step → rescaling → the first-mode projection → the very weak integrated equation → the critical radial ODE → Steps 3–4 (critical case), extraction + the path estimate. -/
def t7_crit_of_nodes_statement : Prop :=
  t7_setup_statement → t7_rescale_statement → t7_first_mode_statement → t7_vw_to_int_statement →
  t7_ode_crit_statement → t7_step34_crit_statement → t7_path_statement →
  t7_pointwise_linear_statement → t7_crit_statement

/-- The unit assembly: γ < 1 (the representative statement only), γ = 1 (the critical branch + the baseline bound for ε ≥ ε₀), γ > 1 (the supercritical branch + the baseline bound); max of constants. -/
def t7_unit_of_nodes_statement : Prop :=
  t7_rep_statement → t7_baseline_statement → t7_super_statement → t7_crit_statement →
  main_thm_unit_of_inputs_statement

end PaperFormalization.Internal

end
