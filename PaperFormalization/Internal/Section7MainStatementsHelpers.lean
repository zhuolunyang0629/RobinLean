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

/-! # Theorem 1.2: statements of intermediate claims (Section7MainStatementsHelpers)

Helpers for the unit (μ = 1) configuration of Theorem 1.2 / Lemma 7.3: abbreviations of Theorem 1.2's `let`s at μ = 1, the
frame/graph predicates, the packed solution predicate `t7Sol` and the normalized radial problem.

Proof-free statements of the intermediate claims in the proof of Theorem 1.2.
Definitions only; nothing here asserts any statement. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- index of `x₁` -/
abbrev t7i1 (n : ℕ) (hn : 2 ≤ n) : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩

/-- index of `xₙ` -/
abbrev t7iN (n : ℕ) (hn : 2 ≤ n) : Fin n :=
  ⟨n - 1, Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hn) Nat.one_pos⟩

/-- index of `t₁` in `ℝ^{n-1}` -/
abbrev t7j1 (n : ℕ) (hn : 2 ≤ n) : Fin (n - 1) :=
  ⟨0, Nat.sub_pos_of_lt (lt_of_lt_of_le one_lt_two hn)⟩

noncomputable abbrev t7eN (n : ℕ) (hn : 2 ≤ n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (t7iN n hn) (1 : ℝ)

/-- `Ω = B₅` -/
noncomputable abbrev t7Ω (n : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 5, Metric.isOpen_ball⟩

/-- `D 0 = B₁((1+ε/2)eₙ)`, `D 1 = B₁(−(1+ε/2)eₙ)` (as in Lemma 7.3) -/
noncomputable abbrev t7D (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := fun i =>
  ⟨Metric.ball ((if i = 0 then 1 + ε / 2 else -(1 + ε / 2)) • t7eN n hn) 1, Metric.isOpen_ball⟩

/-- reference shapes `B 0 = B₁(eₙ)`, `B 1 = B₁(−eₙ)` (touching at 0) -/
noncomputable abbrev t7B (n : ℕ) (hn : 2 ≤ n) : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := fun i =>
  ⟨Metric.ball ((if i = 0 then (1 : ℝ) else -1) • t7eN n hn) 1, Metric.isOpen_ball⟩

noncomputable abbrev t7U (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (t7Ω n : Set (EuclideanSpace ℝ (Fin n))) \ closure ((t7D n hn ε 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ t7D n hn ε 1)

noncomputable abbrev t7SΩ (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (t7Ω n : Set (EuclideanSpace ℝ (Fin n))))

/-- `|x′|` -/
noncomputable abbrev t7xp (n : ℕ) (hn : 2 ≤ n) : EuclideanSpace ℝ (Fin n) → ℝ := fun x => Real.sqrt (‖x‖ ^ 2 - x (t7iN n hn) ^ 2)

/-- `h(s) = 1 − √(1 − s²)` -/
noncomputable abbrev t7hgr : ℝ → ℝ := fun s => 1 - Real.sqrt (1 - s ^ 2)

/-- The narrow region `Ω_r` of the unit configuration (Theorem 1.2's `narrow` at μ = 1) -/
noncomputable abbrev t7narrow (n : ℕ) (hn : 2 ≤ n) (ε r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ t7U n hn ε | t7xp n hn x < 1 ∧ -ε / 2 - t7hgr (t7xp n hn x) < x (t7iN n hn) ∧
    x (t7iN n hn) < ε / 2 + t7hgr (t7xp n hn x) ∧ t7xp n hn x < r}

/-- `α` at μ = 1 (the radial-ODE exponent) -/
noncomputable abbrev t7alpha (n : ℕ) (γ : ℝ) : ℝ :=
  (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2

/-- The point `(t, z)` (first `n − 1` coordinates `t`, last coordinate `z`) -/
noncomputable abbrev t7Lift (n : ℕ) (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n => if hj : (j : ℕ) < n - 1 then t ⟨j, hj⟩ else z)

/-- The coordinate frame: `Q x = (x′, xₙ)` -/
def t7_frame (n : ℕ) (hn : 2 ≤ n) (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n), (Q x).snd = x (t7iN n hn) ∧
    ∀ j : Fin (n - 1), (Q x).fst j = x ⟨j, lt_of_lt_of_le j.isLt (Nat.sub_le n 1)⟩

/-- The two graphs of the unit configuration on `ball 0 R₀`: `h 0 = h(|t|)`, `h 1 = −h(|t|)` -/
def t7_graphs (n : ℕ) (R₀ : ℝ) (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀) : Prop :=
  ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    (h i).val t = (if i = 0 then t7hgr ‖t‖ else -t7hgr ‖t‖)

/-- `u` is the solution of (robin) for the unit configuration with gap `ε`, bonding `γ`, conductivities `k`
and datum `x₁` (all proof binders of the phase-geometry data packed existentially). -/
def t7Sol (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (k : Fin 2 → ℝ) (ε : ℝ)
    (u : ↥(Sobolev.piecewise_h1_subspace (t7Ω n) (t7D n hn ε 0) (t7D n hn ε 1))) : Prop :=
  ∃ (hγ : 0 < γ) (hk : ∀ i, 0 < k i) (hε : 0 < ε)
    (hΩ_bounded : Bornology.IsBounded (t7Ω n : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary (t7Ω n))
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (t7D n hn ε i))
    (hD_inside : ∀ i, (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) ⊆ (t7Ω n : Set (EuclideanSpace ℝ (Fin n))))
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (t7D n hn ε 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ t7D n hn ε 1,
      ∀ y ∈ frontier (t7Ω n : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap_value : ∀ x ∈ (t7D n hn ε 0 : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (t7D n hn ε 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (φ : Lp ℝ 2 (t7SΩ n)),
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[t7SΩ n] (fun x => x (t7i1 n hn)) ∧
    Section2.is_robin_solution n hn (t7Ω n) (t7D n hn ε) hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u

/-- Normalized homogeneous radial problem at `(ε, γ)` (the hypotheses of the radial-ODE uniqueness). -/
def t7_ode_normalized (n : ℕ) (ε γ : ℝ) (h : ℝ → ℝ) : Prop :=
  let L : (ℝ → ℝ) → ℝ → ℝ := fun f r =>
    deriv (deriv f) r + (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv f r -
      (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * f r
  ContinuousOn h (Set.Icc 0 (1 / 2 : ℝ)) ∧ ContDiffOn ℝ ∞ h (Set.Ioc 0 (1 / 2 : ℝ)) ∧
    (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ), L h r = 0) ∧ h 0 = 0 ∧ h (1 / 2) = 1 / 2

end PaperFormalization.Internal

end
