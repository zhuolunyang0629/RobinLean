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
public import PaperFormalization.Internal.Section7LinearPos

/-!
# Lemma 7.3 linear comparison: proof provider (input-free)

Proof of the frozen theorem `PaperFormalization.Section7.linear_lower` by the internal theorem
`Internal.section7_linear_lower`, whose type `Internal.linear_lower_statement` has a body
byte-identical to the frozen statement. No External module is imported.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization

namespace PaperFormalization.Providers

theorem linear_lower_result :
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (hγ : 0 < γ), 1 ≤ γ →
  ∀ (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i) (ε : ℝ) (hε : 0 < ε), ε < 1 / 4 →
  let i₁ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩
  let iₙ : Fin n := ⟨n - 1, Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hn) Nat.one_pos⟩
  let eₙ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single iₙ (1 : ℝ)
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 5, Metric.isOpen_ball⟩
  let D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := fun i =>
    ⟨Metric.ball ((if i = 0 then 1 + ε / 2 else -(1 + ε / 2)) • eₙ) 1, Metric.isOpen_ball⟩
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
  (∀ᵐ x ∂volume.restrict U, 0 ≤ x i₁ → x i₁ ≤ u.val.fst.fst x) ∧
  (∀ i : Fin 2, ∀ᵐ x ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n))),
    0 ≤ x i₁ → x i₁ / (1 + k i * γ) ≤ u.val.snd.fst x) ∧
  (∀ᵐ x ∂volume.restrict U, x i₁ ≤ 0 → u.val.fst.fst x ≤ x i₁) ∧
  (∀ i : Fin 2, ∀ᵐ x ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n))),
    x i₁ ≤ 0 → u.val.snd.fst x ≤ x i₁ / (1 + k i * γ)) :=
  Internal.section7_linear_lower

end PaperFormalization.Providers

end
