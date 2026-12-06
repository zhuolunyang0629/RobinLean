module

public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2HhalfBoundary
public import PaperFormalization.Frozen.Section3SupNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Connected.Basic
import PaperFormalization.Providers.Section7Optimality

/-! # Theorem 1.2 optimality with γ-dependent constants

Statement of Theorem 1.2; the constants c, C are chosen after γ.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Section7

theorem main_thm :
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
      Section3.section3SupNorm (narrow (c * Real.sqrt ε)) (fderiv ℝ v)) := by exact Providers.main_thm_result

end PaperFormalization.Section7

end
