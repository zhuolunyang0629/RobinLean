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
public import PaperFormalization.Internal.Section7LinearStatements

/-! # Theorem 1.2: statements of intermediate claims (Section7MainStatementsIF)

Copies of the external statements: Theorem 1.2 (`main_thm`, with γ before `c, C`), Lemma 7.3 (`linear_lower`) and the three radial ODE lemmas (binders as `∀`).

Proof-free statements of the intermediate claims in the proof of Theorem 1.2.
Definitions only; nothing here asserts any statement. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Theorem 1.2 (copy of `main_thm`, with γ before `c, C`). -/
def main_thm_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (μ : ℝ) (hμ : 0 < μ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (γ : ℝ) (hγ : 0 < γ),
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ (ε : ℝ) (hε : 0 < ε), ε < 1 / (4 * μ) →
  let i₁ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩
  let iₙ : Fin n := ⟨n - 1, Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hn) Nat.one_pos⟩
  let eₙ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single iₙ (1 : ℝ)
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (5 / μ), Metric.isOpen_ball⟩
  let D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := fun i =>
    ⟨Metric.ball ((if i = 0 then 1 / μ + ε / 2 else -(1 / μ + ε / 2)) • eₙ) (1 / μ),
      Metric.isOpen_ball⟩
  ∀ (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y),
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
  let SΩ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
    (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  ∀ (φ : Lp ℝ 2 SΩ),
  (φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[SΩ] (fun x => x i₁) →
  ∀ (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u →
  let xp : EuclideanSpace ℝ (Fin n) → ℝ := fun x => Real.sqrt (‖x‖ ^ 2 - x iₙ ^ 2)
  let hgr : ℝ → ℝ := fun s => 1 / μ - Real.sqrt ((1 / μ) ^ 2 - s ^ 2)
  let narrow : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun r =>
    {x ∈ U | xp x < 1 / μ ∧ -ε / 2 - hgr (xp x) < x iₙ ∧ x iₙ < ε / 2 + hgr (xp x) ∧ xp x < r}
  let α := (-((n : ℝ) - 1) +
    Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ)))) / 2
  ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiffOn ℝ 1 v U ∧
    v =ᵐ[volume.restrict U] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    (γ = 1 / μ → ENNReal.ofReal (1 / C * |Real.log ε|) ≤
      Section3.section3SupNorm (narrow (c * Real.sqrt ε)) (fderiv ℝ v)) ∧
    (1 / μ < γ → ENNReal.ofReal (1 / C * ε ^ ((α - 1) / 2)) ≤
      Section3.section3SupNorm (narrow (c * Real.sqrt ε)) (fderiv ℝ v))

/-- Radial ODE (copy of `exists_unique_radial_ode_solution_with_bounds`, binders as `∀`). -/
def radial_ode_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε),
    ∃ C : ℝ, 0 < C ∧
      ∀ γ : ℝ, 1 < γ →
        let α : ℝ :=
          (-((n : ℝ) - 1) +
            Real.sqrt (((n : ℝ) - 1) ^ 2 +
              4 * ((n : ℝ) - 2 + 2 / γ))) / 2
        let L : (ℝ → ℝ) → ℝ → ℝ := fun f r =>
          deriv (deriv f) r +
            (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv f r -
            (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * f r
        ∃ h : ℝ → ℝ,
          ContinuousOn h (Set.Icc 0 (1 / 2 : ℝ)) ∧
          ContDiffOn ℝ ∞ h (Set.Ioc 0 (1 / 2 : ℝ)) ∧
          (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ), L h r = 0) ∧
          h 0 = 0 ∧
          h (1 / 2) = 1 / 2 ∧
          (∀ k : ℝ → ℝ,
            ContinuousOn k (Set.Icc 0 (1 / 2 : ℝ)) →
            ContDiffOn ℝ ∞ k (Set.Ioc 0 (1 / 2 : ℝ)) →
            (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ), L k r = 0) →
            k 0 = 0 →
            k (1 / 2) = 1 / 2 →
            Set.EqOn k h (Set.Icc 0 (1 / 2 : ℝ))) ∧
          (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ),
            r < h r ∧ h r < min (C * r) (Real.rpow r α)) ∧
          StrictMonoOn h (Set.Icc 0 (1 / 2 : ℝ))

/-- Radial ODE bounds (copy of `radial_ode_solution_lower_barrier_and_two_sided_bounds`). -/
def radial_ode_bounds_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n),
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ ε : ℝ, 0 < ε →
        ∀ γ : ℝ, 1 < γ →
          let α : ℝ :=
            (-((n : ℝ) - 1) +
              Real.sqrt (((n : ℝ) - 1) ^ 2 +
                4 * ((n : ℝ) - 2 + 2 / γ))) / 2
          let L : (ℝ → ℝ) → ℝ → ℝ := fun f r =>
            deriv (deriv f) r +
              (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv f r -
              (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * f r
          ∀ h : ℝ → ℝ,
            ContinuousOn h (Set.Icc 0 (1 / 2 : ℝ)) →
            ContDiffOn ℝ ∞ h (Set.Ioc 0 (1 / 2 : ℝ)) →
            (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ), L h r = 0) →
            h 0 = 0 →
            h (1 / 2) = 1 / 2 →
            (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ),
              Real.rpow 2 (α - 1) *
                max (Real.rpow r α - Real.rpow (2 * Real.sqrt ε) α) 0 < h r) ∧
            (ε < (1 / 4 : ℝ) →
              ∀ r ∈ Set.Ioo 0 (min (1 / 2 : ℝ) (4 * Real.sqrt ε)),
                C₁ * Real.rpow ε ((α - 1) / 2) * r ≤ h r ∧
                h r ≤ C₂ * Real.rpow ε ((α - 1) / 2) * r)

/-- Critical radial ODE (copy of `critical_radial_ode_identity_solution_unique`). -/
def critical_radial_ode_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε),
    let L : (ℝ → ℝ) → ℝ → ℝ := fun f r =>
      deriv (deriv f) r +
        (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv f r -
        (((n : ℝ) - 2) / r ^ 2 + 2 * (1 / (ε + r ^ 2))) * f r
    let h : ℝ → ℝ := fun r => r
    ContinuousOn h (Set.Icc 0 (1 / 2 : ℝ)) ∧
    ContDiffOn ℝ ∞ h (Set.Ioc 0 (1 / 2 : ℝ)) ∧
    (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ), L h r = 0) ∧
    h 0 = 0 ∧
    h (1 / 2) = 1 / 2 ∧
    (∀ k : ℝ → ℝ,
      ContinuousOn k (Set.Icc 0 (1 / 2 : ℝ)) →
      ContDiffOn ℝ ∞ k (Set.Ioc 0 (1 / 2 : ℝ)) →
      (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ), L k r = 0) →
      k 0 = 0 →
      k (1 / 2) = 1 / 2 →
      Set.EqOn k h (Set.Icc 0 (1 / 2 : ℝ)))

end PaperFormalization.Internal

end
