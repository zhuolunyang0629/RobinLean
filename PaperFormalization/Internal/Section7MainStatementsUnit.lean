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

/-! # Theorem 1.2: statements of intermediate claims (Section7MainStatementsUnit)

The unit case (Theorem 1.2 at μ = 1), the input lists of the Theorem 1.2 assembly, and the dilation contracts (the `H¹`/trace dilation statement, the Robin dilation statement, the dilation constants statement).

Proof-free statements of the intermediate claims in the proof of Theorem 1.2.
Definitions only; nothing here asserts any statement. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The unit case. Theorem 1.2 at μ = 1 (the frame of Lemma 7.3). -/
def main_thm_unit_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (γ : ℝ) (hγ : 0 < γ),
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ (ε : ℝ) (hε : 0 < ε), ε < 1 / 4 →
  let i₁ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩
  let iₙ : Fin n := ⟨n - 1, Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hn) Nat.one_pos⟩
  let eₙ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single iₙ (1 : ℝ)
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 5, Metric.isOpen_ball⟩
  let D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := fun i =>
    ⟨Metric.ball ((if i = 0 then 1 + ε / 2 else -(1 + ε / 2)) • eₙ) 1,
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
  let hgr : ℝ → ℝ := fun s => 1 - Real.sqrt (1 - s ^ 2)
  let narrow : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun r =>
    {x ∈ U | xp x < 1 ∧ -ε / 2 - hgr (xp x) < x iₙ ∧ x iₙ < ε / 2 + hgr (xp x) ∧ xp x < r}
  let α := (-((n : ℝ) - 1) +
    Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2
  ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiffOn ℝ 1 v U ∧
    v =ᵐ[volume.restrict U] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    (γ = 1 → ENNReal.ofReal (1 / C * |Real.log ε|) ≤
      Section3.section3SupNorm (narrow (c * Real.sqrt ε)) (fderiv ℝ v)) ∧
    (1 < γ → ENNReal.ofReal (1 / C * ε ^ ((α - 1) / 2)) ≤
      Section3.section3SupNorm (narrow (c * Real.sqrt ε)) (fderiv ℝ v))

/-- Inputs of the Theorem 1.2 route (statements only). -/
def main_thm_unit_of_inputs_statement : Prop :=
  linear_lower_statement → section5_physical_reduction_statement → section5_uniform_holder_statement →
  section2_inclusion_holder_statement → section3_local_estimates_statement →
  Internal.section5_a01_gt811_smooth_statement → radial_ode_statement → radial_ode_bounds_statement →
  critical_radial_ode_statement → main_thm_unit_statement

/-- Final assembly. `main_thm_of_inputs`: the premise list of the Theorem 1.2 assembly. -/
def main_thm_of_inputs_statement : Prop :=
  linear_lower_statement → section5_physical_reduction_statement → section5_uniform_holder_statement →
  section2_inclusion_holder_statement → section3_local_estimates_statement →
  Internal.section5_a01_gt811_smooth_statement → radial_ode_statement → radial_ode_bounds_statement →
  critical_radial_ode_statement → main_thm_statement

/-- The dilation statement. Dilation `x ↦ μx` of the Theorem 1.2 configuration: the solution `u` at
`(μ, γ, ε)` gives the unit solution `u′ = μ u(·/μ)` at `(μγ, με)`, `k` unchanged. -/
def t7_robin_dilation_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (μ : ℝ) (hμ : 0 < μ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (γ : ℝ) (hγ : 0 < γ) (ε : ℝ) (hε : 0 < ε), ε < 1 / (4 * μ) →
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
  ∃ u' : ↥(Sobolev.piecewise_h1_subspace (t7Ω n) (t7D n hn (μ * ε) 0) (t7D n hn (μ * ε) 1)),
    t7Sol n hn (μ * γ) k (μ * ε) u' ∧
    ∀ᵐ x ∂volume.restrict U, u'.val.fst.fst (μ • x) = μ * u.val.fst.fst x

/-- The `H¹`/trace dilation statement. Dilation `x ↦ s x` transports `H¹` pairs (gradient `× s⁻¹`) and boundary
traces (`H^{n−1}`-a.e. on `∂W`). -/
def dilation_h1_trace_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (s : ℝ), 0 < s →
  ∀ (W W' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))) (hl : Geometry.has_lipschitz_boundary W)
    (hb' : Bornology.IsBounded (W' : Set (EuclideanSpace ℝ (Fin n)))) (hl' : Geometry.has_lipschitz_boundary W'),
  (W' : Set (EuclideanSpace ℝ (Fin n))) = (fun x => s • x) '' (W : Set (EuclideanSpace ℝ (Fin n))) →
  ∀ w : ↥(Sobolev.h1_subspace W), ∃ w' : ↥(Sobolev.h1_subspace W'),
    (∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))), w'.val.fst (s • x) = w.val.fst x) ∧
    (∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))), w'.val.snd (s • x) = s⁻¹ • w.val.snd x) ∧
    (∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n)))),
      Section2.boundary_trace n hn W' hb' hl' w' (s • x) = Section2.boundary_trace n hn W hb hl w x)

/-- The Robin dilation statement: the Robin weak form, datum and configuration under the dilation, from the `H¹`/trace dilation statement. -/
def t7_robin_dilation_of_transport_statement : Prop :=
  dilation_h1_trace_statement → t7_robin_dilation_statement

/-- The dilation constants statement: constants (`c = c′/√μ`, `C = C′·max(1 + |log μ|/log 4, μ^{1/2}, 1)`),
`v = μ⁻¹ v′(μ ·)`, `narrow_μ(r) = μ⁻¹ narrow₁(μ r)`, `α(μ,γ) = α(1,μγ)`. -/
def t7_dilation_of_transport_statement : Prop :=
  t7_robin_dilation_statement → main_thm_unit_statement → main_thm_statement

end PaperFormalization.Internal

end
