module

public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
import PaperFormalization.Internal.Section2SepRegularityFinite

/-! # Separated regularity: the separated Hölder and inclusion Hölder estimates after their constants, specialised to one Robin solution

The hypotheses are the bodies of `section2_separated_local_holder_statement` (the separated Hölder estimate) and
`section2_preliminary_inclusion_holder_of_inputs` (the inclusion Hölder estimate) after their constants (copied); the inclusion Hölder estimate
is used with the identity rotation. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The separated Hölder estimate after its constant, specialised to one Robin solution and one inclusion. -/
theorem section2_sep_reg_sep0_apply {n : ℕ} {hn : 2 ≤ n} {β : ℝ≥0} {γ₀ : ℝ}
    {B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {r C : ℝ}
    (hS0 : ∀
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
        (γ : ℝ) (hγ : 0 < γ) (hγ_lower : γ₀ ≤ γ)
        (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
        (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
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
        ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ 1 v (U ∩ Metric.ball x₀ r) ∧
          v =ᵐ[volume.restrict (U ∩ Metric.ball x₀ r)] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
          Section3.section3HolderNorm β (U ∩ Metric.ball x₀ r) v ≤
            ENNReal.ofReal C * eLpNorm φ ∞
              ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
                (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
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
    (γ : ℝ) (hγ : 0 < γ) (hγ_lower : γ₀ ≤ γ)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))
    (hsol : is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u) (i : Fin 2) :
    ∀ (z : EuclideanSpace ℝ (Fin n)), z ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))) →
      Metric.ball z (4 * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      (∀ l : Fin 2, l ≠ i →
        Disjoint (Metric.ball z (4 * r)) (closure (D l : Set (EuclideanSpace ℝ (Fin n))))) →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ),
        ContDiffOn ℝ 1 v (((Ω : Set (EuclideanSpace ℝ (Fin n))) \
          closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) ∩ Metric.ball z r) ∧
        v =ᵐ[volume.restrict (((Ω : Set (EuclideanSpace ℝ (Fin n))) \
          closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) ∩ Metric.ball z r)]
          (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
        section3HolderNorm β (((Ω : Set (EuclideanSpace ℝ (Fin n))) \
          closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) ∩ Metric.ball z r) v ≤
          ENNReal.ofReal C * eLpNorm φ ∞
            ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
              (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))) :=
  fun z hz hb hd => hS0 c D hplacement Ω hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
    hΩ_domain hD_domain hgap γ hγ hγ_lower k hk φ u hsol i z hz hb hd

/-- The inclusion Hölder estimate after its constant, specialised to the identity rotation and one Robin solution. -/
theorem section2_sep_reg_tinside_apply {n : ℕ} {hn : 2 ≤ n} {β : ℝ≥0} {γ₀ : ℝ}
    {B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {CT : ℝ}
    (hTin : ∀
        (R : Fin 2 → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (a : Fin 2 → EuclideanSpace ℝ (Fin n)) (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        (hplacement : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
          (fun x => R i x + a i) '' (B i : Set (EuclideanSpace ℝ (Fin n))))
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
        ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
          v =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)] (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
          ∀ i : Fin 2, ContinuousOn v (closure (D i : Set (EuclideanSpace ℝ (Fin n)))) ∧
            Section3.section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n))) v ≤
              ENNReal.ofReal (CT / k i) * eLpNorm φ ∞
                ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
                  (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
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
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))
    (hsol : is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u) :
    ∃ (vm : EuclideanSpace ℝ (Fin n) → ℝ),
      vm =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)]
        (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      ∀ j : Fin 2, ContinuousOn vm (closure (D j : Set (EuclideanSpace ℝ (Fin n)))) ∧
        section3HolderSeminorm β (D j : Set (EuclideanSpace ℝ (Fin n))) vm ≤
          ENNReal.ofReal (CT / k j) * eLpNorm φ ∞
            ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
              (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))) :=
  hTin (fun _ => LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) c D
    (fun j => section2_sep_reg_placement_refl (hplacement j)) Ω hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hΩ_domain hD_domain hgap hΩ_c1β γ hγ hγ_lower k hk φ f hf
    hf_c1β u hsol

end PaperFormalization.Internal

end
