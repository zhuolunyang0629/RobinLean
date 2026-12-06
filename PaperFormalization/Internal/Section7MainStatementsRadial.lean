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
public import PaperFormalization.Internal.Section7MainStatementsIF
public import PaperFormalization.Internal.Section7MainStatementsHelpers
public import PaperFormalization.Internal.Section7MainStatementsPkg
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

/-! # Theorem 1.2: statements of intermediate claims (Section7MainStatementsRadial)

First-mode projection and the radial ODE: the first-mode projection, the very weak integrated equation, the homogeneous radial ODE, the supercritical radial ODE, the critical radial ODE,
Steps 3–4 (supercritical case), Steps 3–4 (critical case).

Proof-free statements of the intermediate claims in the proof of Theorem 1.2.
Definitions only; nothing here asserts any statement. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The first-mode projection. First spherical mode `V₁(r) = (∫ V(rξ) ξ₁ dP)/(∫ ξ₁² dP)` (P = normalized sphere measure;
`n = 2`: two points) satisfies the very weak radial equation with `A, B` bounds, the Step-3 link and the
Step-4 extraction (`c₀ |V₁(r)| ≤ |V(t)|` for some `|t| = r`). `K₀, c₀` depend only on `n`. -/
def t7_first_mode_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n), ∃ (K₀ c₀ : ℝ), 1 ≤ K₀ ∧ 0 < c₀ ∧
  ∀ (ε γ C β κ : ℝ) (s b : EuclideanSpace ℝ (Fin (n - 1))) (V : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hε : 0 < ε) (hγ : 0 < γ),
  t7_reduced_pkg n hn 1 ε γ C β κ s b V hε hγ →
  ∃ (V₁ A H : ℝ → ℝ), t7_radial_vw n 1 ε γ (K₀ * C) β (s (t7j1 n hn)) V₁ A H ∧
    (b (t7j1 n hn) ≤ 0 → ∀ r ∈ Set.Ioo (0 : ℝ) 1, κ * r ≤ V₁ r) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ t : EuclideanSpace ℝ (Fin (n - 1)), ‖t‖ = r ∧ c₀ * |V₁ r| ≤ |V t|)

/-- The very weak integrated equation. Very weak ⇒ integrated form (1-D du Bois-Reymond with the weight ρ). Input-free. -/
def t7_vw_to_int_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (R ε γ C β s₁ : ℝ) (V A H : ℝ → ℝ), 0 < R → 0 < ε → 0 < γ →
  t7_radial_vw n R ε γ C β s₁ V A H → t7_radial_int n R ε γ C β s₁ V A H

/-- The homogeneous radial ODE. Integrated homogeneous radial equation on `(0,1)` + continuity at 0 + `k(0) = 0` ⇒
`k = 2k(1/2)·h` on `[0,1/2]` (bootstrap to `C^∞`, then the uniqueness; γ = 1 via the critical lemma). -/
def t7_ode_homogeneous_statement : Prop :=
  radial_ode_statement → critical_radial_ode_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (ε γ : ℝ), 0 < ε → 1 ≤ γ →
  let ρ : ℝ → ℝ := fun r => r ^ (n - 2) * (ε + r ^ 2)
  let c : ℝ → ℝ := fun r => ((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))
  ∀ (k h : ℝ → ℝ) (κ₀ : ℝ), t7_ode_normalized n ε γ h →
  ContinuousOn k (Set.Ico 0 1) → k 0 = 0 →
  (∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
    k b - k a = ∫ τ in a..b, (κ₀ + ∫ σ in (1 / 2 : ℝ)..τ, ρ σ * c σ * k σ) / ρ τ) →
  ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), k r = 2 * k (1 / 2) * h r

/-- The supercritical radial ODE. Reduction of order + the radial ODE: `|V − C₁(ε) h| ≤ C₂ r^{1+min(α,β)}`. -/
def t7_ode_super_statement : Prop :=
  radial_ode_statement → radial_ode_bounds_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ), 1 < γ → ∀ (C β : ℝ), 0 ≤ C → 0 < β → β ≤ 1 →
  ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
  ∀ (V A H : ℝ → ℝ), t7_radial_int n 1 ε γ C β 0 V A H →
  ∀ h : ℝ → ℝ, t7_ode_normalized n ε γ h →
  ∃ C₁ : ℝ, ∀ r ∈ Set.Ioc 0 (1 / 2 : ℝ), |V r - C₁ * h r| ≤ C₂ * r ^ (1 + min (t7alpha n γ) β)

/-- The critical radial ODE. `h = r`, explicit logarithmic particular solution, `|C₁(ε)| ≤ C₂`. -/
def t7_ode_crit_statement : Prop :=
  critical_radial_ode_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (C β : ℝ), 0 ≤ C → 0 < β → β ≤ 1 →
  ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
  ∀ (V A H : ℝ → ℝ) (s₁ : ℝ), |s₁| ≤ C → t7_radial_int n 1 ε 1 C β s₁ V A H →
  ∃ C₁ : ℝ, |C₁| ≤ C₂ ∧ ∀ r ∈ Set.Ioc 0 (1 / 2 : ℝ),
    |V r - C₁ * r - s₁ / (2 * ((n : ℝ) + 1)) * r * (Real.log (ε + 1 / 4) - Real.log (ε + r ^ 2))| ≤
      C₂ * r ^ (1 + β)

/-- The supercritical radial ODE / the critical radial ODE from the homogeneous radial ODE (the particular-solution parts are the remaining work). -/
def t7_ode_super_of_hom_statement : Prop := t7_ode_homogeneous_statement → t7_ode_super_statement

def t7_ode_crit_of_hom_statement : Prop := t7_ode_homogeneous_statement → t7_ode_crit_statement

/-- Steps 3–4 (supercritical case) (one-dimensional part, γ > 1). Step 3 (`C₁(ε) ≥ κ r₀^{1−α}/2`) and Step 4
(`V(4√ε) ≥ c₃ ε^{α/2}`, lower barrier of `radial_ode_bounds_statement`). -/
def t7_step34_super_statement : Prop :=
  radial_ode_statement → radial_ode_bounds_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ), 1 < γ → ∀ (C₂ m κ : ℝ), 0 < C₂ → 0 < m → 0 < κ →
  ∃ ε₀ c₃ : ℝ, 0 < ε₀ ∧ 0 < c₃ ∧ ∀ (ε : ℝ), 0 < ε → ε < ε₀ →
  ∀ (V h : ℝ → ℝ), t7_ode_normalized n ε γ h →
  (∃ C₁ : ℝ, ∀ r ∈ Set.Ioc 0 (1 / 2 : ℝ), |V r - C₁ * h r| ≤ C₂ * r ^ (1 + m)) →
  (∀ r ∈ Set.Ioc 0 (1 / 2 : ℝ), κ * r ≤ V r) →
  c₃ * ε ^ (t7alpha n γ / 2) ≤ V (4 * Real.sqrt ε)

/-- Steps 3–4 (critical case) (evaluation, γ = 1). `V(√ε) ≥ c₃ √ε |log ε|`. -/
def t7_step34_crit_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (C₂ β s₀ : ℝ), 0 < C₂ → 0 < β → 0 < s₀ →
  ∃ ε₀ c₃ : ℝ, 0 < ε₀ ∧ 0 < c₃ ∧ ∀ (ε : ℝ), 0 < ε → ε < ε₀ →
  ∀ (V : ℝ → ℝ) (s₁ C₁ : ℝ), s₀ ≤ s₁ → |C₁| ≤ C₂ →
  (∀ r ∈ Set.Ioc 0 (1 / 2 : ℝ),
    |V r - C₁ * r - s₁ / (2 * ((n : ℝ) + 1)) * r * (Real.log (ε + 1 / 4) - Real.log (ε + r ^ 2))| ≤
      C₂ * r ^ (1 + β)) →
  c₃ * Real.sqrt ε * |Real.log ε| ≤ V (Real.sqrt ε)

end PaperFormalization.Internal

end
