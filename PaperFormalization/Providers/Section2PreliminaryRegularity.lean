module

public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import Mathlib.Topology.Connected.Basic
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section2C1BetaBoundaryCharacter
public import PaperFormalization.Internal.Section2TPOfInputs
import PaperFormalization.External.GT836Variable
import PaperFormalization.External.dongli_thm26_identity
import PaperFormalization.External.evans_morrey

/-!
# Joint printed preliminary regularity: proof provider (conditional on GT 8.36, Dong–Li, Evans–Morrey)

Proof of the frozen theorem `PaperFormalization.Section2.preliminary_regularity`
from `Internal.section2_preliminary_regularity_of_inputs`,
applied to the three External inputs `External.GT836Variable` (GT 8.36),
`External.dongli_thm26_identity` (Dong–Li) and `External.evans_morrey` (Evans–Morrey).
Within the import closure of this proof, only this module imports the External modules.
-/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff BigOperators
open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Providers

theorem preliminary_regularity_result
    (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (hβ_pos : 0 < β) (hβ_lt : β < 1)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    (R₀ : ℝ) (hR₀ : 0 < R₀)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_bounded : ∀ i, Bornology.IsBounded (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_domain : ∀ i, IsConnected (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_c1β : ∀ i, section2_has_c1beta_boundary β (B i))
    (rΩ MΩ : ℝ) (hrΩ : 0 < rΩ) (hMΩ : 0 < MΩ) :
  ∃ C : ℝ, 0 < C ∧ ∀
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (c₁ c₂ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hgraphs : Section3.section3_graph_geometry R₀ c₁ c₂ h)
    (hcontact : closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0})
    (hfaces : ∀ i, Section3.section3Graph 0 Q 0 R₀ h i ⊆ frontier (B i : Set (EuclideanSpace ℝ (Fin n))))
    (ε : ℝ) (hε : 0 < ε) (a : EuclideanSpace ℝ (Fin n))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hplacement : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) '' (B i : Set (EuclideanSpace ℝ (Fin n))))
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
    (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (hΩ_character : section2_c1beta_boundary_character β rΩ MΩ Ω)
    (hclearance_one : ∃ ρ : ℝ, 1 < ρ ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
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
      hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u →
    let U : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
    let V : Set (EuclideanSpace ℝ (Fin n)) := (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1
    let S := U \ Section3.section3GapSet U a Q ε R₀ h 0 (R₀ / 2)
    let F := Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f
    (eLpNorm (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∞ (volume.restrict U) ≤ F ∧
      eLpNorm (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∞ (volume.restrict V) ≤ F) ∧
    ∃ (vMinus vPlus : EuclideanSpace ℝ (Fin n) → ℝ) (hvPlus : ∀ x ∈ U, DifferentiableAt ℝ vPlus x),
      vMinus =ᵐ[volume.restrict V] (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      (∀ i : Fin 2, ContinuousOn vMinus (closure (D i : Set (EuclideanSpace ℝ (Fin n)))) ∧
        Section3.section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n))) vMinus ≤ ENNReal.ofReal (C / k i) * F) ∧
      ContDiffOn ℝ 1 vPlus U ∧
      vPlus =ᵐ[volume.restrict U] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      section2C1BetaNorm β S ⟨vPlus, fun x hx => hvPlus x hx.1⟩ ≤
        ENNReal.ofReal (C * (1 + 1 / k 0 + 1 / k 1)) *
          section2BoundaryC1BetaNorm β (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f :=
  Internal.section2_preliminary_regularity_of_inputs
    External.GT836Variable External.dongli_thm26_identity External.evans_morrey n hn β hβ_pos hβ_lt γ₀ hγ₀ R₀ hR₀ B hB_bounded hB_domain hB_c1β rΩ MΩ hrΩ hMΩ

end PaperFormalization.Providers

end
