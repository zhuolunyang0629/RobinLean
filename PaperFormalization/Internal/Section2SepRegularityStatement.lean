module

public import PaperFormalization.Internal.GT836InteriorStatements
public import PaperFormalization.Internal.DongLiSuppliedH1
public import PaperFormalization.Internal.Section2RegMorrey
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-! # Separated regularity statement (proof-free)

`section2_separated_local_regularity_statement` is a proof-free proposition. The inputs are:
GT 8.36 `GT836V12.gt836_variable_statement`, Dong–Li 2.6 `Internal.dongli_thm26_identity_statement`,
and the Evans–Morrey estimate `Internal.section2_evans_morrey_statement`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

open GT836V12 (gt836_variable_statement)

/-- Separated regularity: `C¹,β` of the plus phase near one inclusion,
with the bound `C (1 + 1/kᵢ) ‖φ‖∞`, `C` chosen before the placement, the domain and the solution. -/
def section2_separated_local_regularity_statement : Prop :=
  gt836_variable_statement → dongli_thm26_identity_statement → section2_evans_morrey_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (hβ_pos : 0 < β) (hβ_lt : β < 1)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_bounded : ∀ i, Bornology.IsBounded (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_domain : ∀ i, IsConnected (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_c1β : ∀ i, section2_has_c1beta_boundary β (B i))
    (r : ℝ) (hr : 0 < r),
  ∃ C : ℝ, 0 < C ∧ ∀
    (c : Fin 2 → EuclideanSpace ℝ (Fin n)) (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hplacement : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => x + c i) '' (B i : Set (EuclideanSpace ℝ (Fin n))))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hΩ_domain : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hD_domain : ∀ i, IsConnected (D i : Set (EuclideanSpace ℝ (Fin n))))
    (hgap : ∃ η : ℝ, 0 < η ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), η ≤ dist x y)
    (hΩ_c1β : section2_has_c1beta_boundary β Ω)
    (γ : ℝ) (hγ : 0 < γ) (hγ_lower : γ₀ ≤ γ)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : f =ᵐ[((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))))] (φ : EuclideanSpace ℝ (Fin n) → ℝ))
    (hf_c1β : section2BoundaryC1BetaNorm β (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f < ⊤)
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
    is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u →
    let U : Set (EuclideanSpace ℝ (Fin n)) :=
      (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
    ∀ (i : Fin 2) (x₀ : EuclideanSpace ℝ (Fin n)),
    x₀ ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))) →
    Metric.ball x₀ (4 * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
    (∀ l : Fin 2, l ≠ i →
      Disjoint (Metric.ball x₀ (4 * r)) (closure (D l : Set (EuclideanSpace ℝ (Fin n))))) →
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : ∀ x ∈ U ∩ Metric.ball x₀ r, DifferentiableAt ℝ v x),
      ContDiffOn ℝ 1 v (U ∩ Metric.ball x₀ r) ∧
      v =ᵐ[volume.restrict (U ∩ Metric.ball x₀ r)] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      section2C1BetaNorm β (U ∩ Metric.ball x₀ r) ⟨v, hv⟩ ≤
        ENNReal.ofReal (C * (1 + 1 / k i)) * eLpNorm φ ∞
          ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))))

end PaperFormalization.Internal

end
