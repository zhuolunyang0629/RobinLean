module

public import PaperFormalization.Internal.Section2SepRegularityProps
public import PaperFormalization.Internal.GT836InteriorStatements
public import PaperFormalization.Frozen.Section2C1BetaBoundaryCharacter
public import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
import PaperFormalization.Internal.Section2SepRegularityCoreK2
import PaperFormalization.Internal.Section2SepHolderPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Separated regularity: the core after the separated Hölder and inclusion Hölder constants

Constants: the local conormal estimate at `(rc, M)` (`C_V`), the interior estimate at `ρ/8` (`C₂`), `ρ = rc/(8(M+1))`;
`C = (3 + 2/(ρ/8)^β) max(C_V (1 + γ₀⁻¹(2C₀ + 1 + C_T)), C₂)`, chosen before the placement, the domain and
the solution. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- Core of separated regularity after the separated Hölder and inclusion Hölder constants (`C₀` at radius `r/2`, `C_T`). -/
theorem section2_sep_reg_core_K (hGT : GT836V12.gt836_variable_statement)
    (hV10 : gt836_local_conormal_statement) (hT1 : section2SepRegLocalTraceProp)
    (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1) (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    (B : Fin 2 → 𝒪 n) (hBb : ∀ i, Bornology.IsBounded (B i : Set (𝔼 n)))
    (hBc : ∀ i, IsConnected (B i : Set (𝔼 n))) (hBβ : ∀ i, section2_has_c1beta_boundary β (B i))
    (r : ℝ) (hr : 0 < r) (rc M : ℝ) (hrc : 0 < rc) (hrcr : rc ≤ r / 4) (hM : 0 < M)
    (C₀ : ℝ) (hC₀ : 0 < C₀)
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
        Metric.ball x₀ (4 * (r / 2)) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        (∀ l : Fin 2, l ≠ i →
          Disjoint (Metric.ball x₀ (4 * (r / 2))) (closure (D l : Set (EuclideanSpace ℝ (Fin n))))) →
        ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ 1 v (U ∩ Metric.ball x₀ (r / 2)) ∧
          v =ᵐ[volume.restrict (U ∩ Metric.ball x₀ (r / 2))] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
          Section3.section3HolderNorm β (U ∩ Metric.ball x₀ (r / 2)) v ≤
            ENNReal.ofReal C₀ * eLpNorm φ ∞
              ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
                (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (CT : ℝ) (hCT : 0 < CT)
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
                  (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))))) :

    ∃ C : ℝ, 0 < C ∧ ∀
    (c : Fin 2 → 𝔼 n) (D : Fin 2 → 𝒪 n)
    (_hplacement : ∀ i, (D i : Set (𝔼 n)) = (fun x => x + c i) '' (B i : Set (𝔼 n)))
    (Ω : 𝒪 n) (hΩ_bounded : Bornology.IsBounded (Ω : Set (𝔼 n)))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (𝔼 n)) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1, ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ ≤ dist x y)
    (_hΩ_domain : IsConnected (Ω : Set (𝔼 n))) (_hD_domain : ∀ i, IsConnected (D i : Set (𝔼 n)))
    (hgap : ∃ η : ℝ, 0 < η ∧
      ∀ x ∈ (D 0 : Set (𝔼 n)), ∀ y ∈ (D 1 : Set (𝔼 n)), η ≤ dist x y)
    (_hΩ_c1β : section2_has_c1beta_boundary β Ω)
    (γ : ℝ) (hγ : 0 < γ) (_hγ_lower : γ₀ ≤ γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))))
    (f : 𝔼 n → ℝ)
    (_hf : f =ᵐ[((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n))))] (φ : 𝔼 n → ℝ))
    (_hf_c1β : section2BoundaryC1BetaNorm β (frontier (Ω : Set (𝔼 n))) f < ⊤)
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
    is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u →
    ∀ (i : Fin 2) (x₀ : 𝔼 n), x₀ ∈ frontier (D i : Set (𝔼 n)) →
    Metric.ball x₀ (4 * r) ⊆ (Ω : Set (𝔼 n)) →
    (∀ l : Fin 2, l ≠ i → Disjoint (Metric.ball x₀ (4 * r)) (closure (D l : Set (𝔼 n)))) →
    section2_c1beta_boundary_character β rc M (D i) →
    ∃ (v : 𝔼 n → ℝ) (hv : ∀ x ∈ ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball x₀ r, DifferentiableAt ℝ v x),
      ContDiffOn ℝ 1 v (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball x₀ r) ∧
      v =ᵐ[volume.restrict (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball x₀ r)] (u.val.fst.fst : 𝔼 n → ℝ) ∧
      section2C1BetaNorm β (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball x₀ r) ⟨v, hv⟩ ≤
        ENNReal.ofReal (C * (1 + 1 / k i)) * eLpNorm φ ∞
          ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
            (frontier (Ω : Set (𝔼 n))))  := by
  obtain ⟨CV, hCV, hV⟩ := section2_sep_reg_v10 hV10 hGT n hn β hβ0 hβ1 rc M hrc hM
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = rc / (8 * (M + 1)) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hρrc : ρ ≤ rc := by rw [hρdef]; exact div_le_self hrc.le (by linarith)
  have hρr : ρ ≤ r / 4 := hρrc.trans hrcr
  obtain ⟨C₂, hC₂, hI⟩ := section2_sep_holder_v12 hGT n hn β hβ0 hβ1 (ρ / 8) (by linarith)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max (CV * (1 + γ₀⁻¹ * (2 * C₀ + 1 + CT))) C₂ := ⟨_, rfl⟩
  have hK1 : CV * (1 + γ₀⁻¹ * (2 * C₀ + 1 + CT)) ≤ K := hKdef ▸ le_max_left _ _
  have hK2 : C₂ ≤ K := hKdef ▸ le_max_right _ _
  have hK0 : 0 < K := hC₂.trans_le hK2
  have hc3 : 0 < 3 + 2 / (ρ / 8) ^ (β : ℝ) := by positivity
  exact ⟨(3 + 2 / (ρ / 8) ^ (β : ℝ)) * K, mul_pos hc3 hK0,
    section2_sep_reg_core_K2 hGT hV10 hT1 n hn β hβ0 hβ1 γ₀ hγ₀ B hBb hBc hBβ r hr rc M hrc hrcr
      hM C₀ hC₀ hS0 CT hCT hTin ρ hρ hρdef hρr CV hCV hV C₂ hC₂ hI K hK1 hK2 hK0⟩

end PaperFormalization.Internal

end
