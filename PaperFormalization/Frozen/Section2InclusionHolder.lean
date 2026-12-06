module

public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import Mathlib.Topology.Connected.Basic
import PaperFormalization.Providers.Section2InclusionHolder

/-! # Inclusion Hölder estimate uniform over rigid placements -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Section2

theorem preliminary_inclusion_holder
    (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (hβ_pos : 0 < β) (hβ_lt : β < 1)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_c1β : ∀ i, section2_has_c1beta_boundary β (B i)) :
  ∃ C : ℝ, 0 < C ∧ ∀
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
          ENNReal.ofReal (C / k i) * eLpNorm φ ∞
            ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
              (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))) := by exact Providers.preliminary_inclusion_holder_result n hn β hβ_pos hβ_lt γ₀ hγ₀ B hB_c1β

end PaperFormalization.Section2

end
