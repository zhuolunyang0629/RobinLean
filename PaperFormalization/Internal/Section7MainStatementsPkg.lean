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

/-! # Theorem 1.2: statements of intermediate claims (Section7MainStatementsPkg)

Package predicates: the Step-1 reduced package, the very weak / integrated first-mode radial equation, and
`t7_l56_package` (`l56_package` with the critical `G̃₂` clause `|G̃₂ + γ⁻¹⟨s,t⟩| ≤ C|t|^{1+β}`).

Proof-free statements of the intermediate claims in the proof of Theorem 1.2.
Definitions only; nothing here asserts any statement. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Reduced package on `ball 0 R ⊂ ℝ^{n−1}` (Step 1 output): continuous bounded `V` = the reduced function,
the weak reduced equation (μ = 1) with forcing bounds (FG_bound_2) — the linear part `−γ⁻¹⟨s,t⟩` of
`G` kept apart (critical case) — and the Step-3 half-space sign `(V + ⟨b,·⟩ − κ t₁) t₁ ≥ 0`. -/
def t7_reduced_pkg (n : ℕ) (hn : 2 ≤ n) (R ε γ C β κ : ℝ) (s b : EuclideanSpace ℝ (Fin (n - 1))) (V : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hε : 0 < ε) (hγ : 0 < γ) : Prop :=
  0 < R ∧ 0 ≤ C ∧ 0 < β ∧ β ≤ 1 ∧
  ContinuousOn V (Metric.ball 0 R) ∧ (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, |V t| ≤ C) ∧
  (∃ (vb : ↥(Sobolev.h1_subspace
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, Metric.isOpen_ball⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))))))
    (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1))) (G : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    (vb.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)] V ∧
    section5_is_reduced_solution ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ vb F G ∧
    ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R),
      ‖F t‖ ≤ C * ‖t‖ * (ε + ‖t‖ ^ 2) ∧
      |G t + γ⁻¹ * inner ℝ s t| ≤ C * (ε + ‖t‖ ^ 2) + C * ‖t‖ ^ (1 + β)) ∧
  ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, 0 ≤ (V t + inner ℝ b t - κ * t (t7j1 n hn)) * t (t7j1 n hn)

/-- Very weak first-mode radial equation on `(0, R)`:
`(ρV′)′ − ρcV = ρ(A′ + H − (s₁/γ) r/(ε+r²))`, `ρ = r^{n−2}(ε+r²)`, `c = (n−2)/r² + 2/(γ(ε+r²))`,
tested against `ψ ∈ C_c^∞(0,R)` (the `A′` term integrated by parts), with the `A, B` bounds. -/
def t7_radial_vw (n : ℕ) (R ε γ C β s₁ : ℝ) (V A H : ℝ → ℝ) : Prop :=
  let ρ : ℝ → ℝ := fun r => r ^ (n - 2) * (ε + r ^ 2)
  let c : ℝ → ℝ := fun r => ((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))
  ContinuousOn V (Set.Ico 0 R) ∧ V 0 = 0 ∧
  (∀ r ∈ Set.Ioo 0 R, |V r| ≤ C ∧ |A r| ≤ C * r ∧ |H r| ≤ C + C * r ^ (1 + β) / (ε + r ^ 2)) ∧
  AEStronglyMeasurable A (volume.restrict (Set.Ioo 0 R)) ∧
  AEStronglyMeasurable H (volume.restrict (Set.Ioo 0 R)) ∧
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo 0 R →
    ∫ r in Set.Ioo 0 R, V r * (deriv (fun r => ρ r * deriv ψ r) r - ρ r * c r * ψ r) =
      ∫ r in Set.Ioo 0 R, (-(ρ r * A r * deriv ψ r) - deriv ρ r * A r * ψ r + ρ r * H r * ψ r -
        (s₁ / γ) * ρ r * (r / (ε + r ^ 2)) * ψ r)

/-- Integrated (first-integral) form of the same equation:
`V b − V a = ∫_a^b (A + (κ₀ + ∫_{R/2}^τ J)/ρ)`, `J = ρcV − ρ′A + ρH − (s₁/γ)ρ r/(ε+r²)`. -/
def t7_radial_int (n : ℕ) (R ε γ C β s₁ : ℝ) (V A H : ℝ → ℝ) : Prop :=
  let ρ : ℝ → ℝ := fun r => r ^ (n - 2) * (ε + r ^ 2)
  let c : ℝ → ℝ := fun r => ((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))
  let J : ℝ → ℝ := fun r => ρ r * c r * V r - deriv ρ r * A r + ρ r * H r -
    (s₁ / γ) * ρ r * (r / (ε + r ^ 2))
  ContinuousOn V (Set.Ico 0 R) ∧ V 0 = 0 ∧
  (∀ r ∈ Set.Ioo 0 R, |V r| ≤ C ∧ |A r| ≤ C * r ∧ |H r| ≤ C + C * r ^ (1 + β) / (ε + r ^ 2)) ∧
  (∀ a ∈ Set.Ioo 0 R, ∀ b ∈ Set.Ioo 0 R, IntervalIntegrable J volume a b) ∧
  ∃ κ₀ : ℝ,
    (∀ a ∈ Set.Ioo 0 R, ∀ b ∈ Set.Ioo 0 R,
      IntervalIntegrable (fun τ => A τ + (κ₀ + ∫ σ in (R / 2)..τ, J σ) / ρ τ) volume a b) ∧
    ∀ a ∈ Set.Ioo 0 R, ∀ b ∈ Set.Ioo 0 R,
      V b - V a = ∫ τ in a..b, (A τ + (κ₀ + ∫ σ in (R / 2)..τ, J σ) / ρ τ)

/-- Package. `l56_package` with the `G̃₂` clause replaced by `|G̃₂ + γ⁻¹⟨s,t⟩| ≤ C|t|^{1+β}` (s = 0 off resonance;
`s = ∇g₀(0) + ∇g₁(0)` at μγ = 1), so the critical linear part is kept. -/
def t7_l56_package (n : ℕ) (hn : 2 ≤ n) (R₀ μ γ ε : ℝ) (β : ℝ≥0) (C : ℝ)
    (hμ : 0 < μ) (hγ : 0 < γ) (hε : 0 < ε) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (w : ↥(Sobolev.h1_subspace W)) (s : EuclideanSpace ℝ (Fin (n - 1))) : Prop :=
  let δ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => ε + (h 0).val t - (h 1).val t
  let X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => a + Q.symm (WithLp.toLp 2
    ((Q y).fst, -ε / 2 + (h 1).val (Q y).fst + δ (Q y).fst * ((Q y).snd + ε) / (2 * ε)))
  let vFlat : EuclideanSpace ℝ (Fin n) → ℝ := fun y => w.val.fst (X y)
  ∃ (Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
    (Y : Set (EuclideanSpace ℝ (Fin n))) = {y | ‖(Q y).fst‖ < R₀ ∧ |(Q y).snd| < ε} ∧
  ∃ DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    MemLp vFlat 2 (volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
    MemLp DV 2 (volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧ Sobolev.has_weak_gradient_on Y vFlat DV ∧
  let ball : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) := ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩
  ∃ vbar : ↥(Sobolev.h1_subspace ball),
  let v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ := fun t z => vFlat (Q.symm (WithLp.toLp 2 (t, z)))
  let d : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ := fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd
  let p : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin (n - 1)) :=
    fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst
  let e : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => (h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2
  ∃ (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (Gtilde₁ Gtilde₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    MemLp F 2 (volume.restrict (Metric.ball 0 R₀)) ∧
    LocallyIntegrableOn Gtilde₁ (Metric.ball 0 R₀) volume ∧
    LocallyIntegrableOn Gtilde₂ (Metric.ball 0 R₀) volume ∧
    section5_is_reduced_solution ball ε μ γ hε hμ hγ vbar F (fun t => Gtilde₁ t + Gtilde₂ t) ∧
    (∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀),
      IntegrableOn (v t) (Set.Ioo (-ε) ε) ∧
      IntegrableOn (p t) (Set.Ioo (-ε) ε) ∧
      IntegrableOn (fun z => |d t z|) (Set.Ioo (-ε) ε) ∧
      vbar.val.fst t = (2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, v t z) ∧
      vbar.val.snd t = (2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, p t z) ∧
      ENNReal.ofReal ‖F t‖ ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (ε * ‖t‖) * ENNReal.ofReal ((2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, |d t z|)) +
          ENNReal.ofReal |e t| * ENNReal.ofReal ‖vbar.val.snd t‖) ∧
      ENNReal.ofReal |Gtilde₁ t| ≤ ENNReal.ofReal C *
        (ENNReal.ofReal ε * eLpNorm (d t) ∞ (volume.restrict (Set.Ioo (-ε) ε)) +
          ENNReal.ofReal (‖t‖ ^ 2 * |vbar.val.fst t|) + ENNReal.ofReal (‖t‖ ^ 2)) ∧
      |Gtilde₂ t + γ⁻¹ * inner ℝ s t| ≤ C * ‖t‖ ^ (1 + (β : ℝ)))

end PaperFormalization.Internal

end
