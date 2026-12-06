module

public import PaperFormalization.Internal.Section2SepRegularityStatement
public import PaperFormalization.Internal.Section2SepRegularityProps
public import PaperFormalization.Frozen.Section2C1BetaBoundaryCharacter
import PaperFormalization.Internal.Section2SepRegularityCoreK
import PaperFormalization.Internal.Section2SepRegularityAux
import PaperFormalization.Internal.Section2SepHolder
import PaperFormalization.Internal.Section2SepHolderStatement
import PaperFormalization.Internal.Section2InclusionHolderOfInputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! # Separated regularity: core assembly and the reduction to the local conormal estimate, the local trace identification, the fixed-shape character and translation invariance

Constants: the separated Hölder estimate at radius `r/2` (`C₀`), the inclusion Hölder estimate (`C_T`), the local conormal estimate at the chart radius `rc` and bound
`M` (`C_V`), the interior estimate at `ρ/8` (`C₂`); `C = (3 + 2/(ρ/8)^β) max(C_V (1 + γ₀⁻¹(2C₀ + 1 + C_T)), C₂)`,
chosen before the placement, the domain and the solution. Gluing of representatives
(`gt836_v10_glue`). `section2_sep_reg_of_parts` takes the local conormal estimate, the local trace identification, the fixed-shape character and the translation
invariance of the frozen character as hypotheses with the exact bodies of the corresponding statements. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

open GT836V12 (gt836_variable_statement)

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- Core of separated regularity: for a fixed chart radius `rc ≤ r/4` and chart bound `M` of the inclusions, the
separated `C¹,β` estimate with constant `C (1 + 1/kᵢ)`; `C` depends on `(n, β, γ₀, B, r, rc, M)`
only. Patches: local-conormal boundary patches `U ∩ B(z, ρ)` (`ρ = rc / (8 (M + 1))`) at frontier points
`z` within `ρ/2`, interior-estimate balls `B(x, ρ/8)` elsewhere; glued by the gluing of representatives at scale `ρ/8`. -/
theorem section2_sep_reg_core (hGT : GT836V12.gt836_variable_statement)
    (hE1 : dongli_thm26_identity_statement) (hE2 : section2_evans_morrey_statement)
    (hV10 : gt836_local_conormal_statement) (hT1 : section2SepRegLocalTraceProp)
    (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1) (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    (B : Fin 2 → 𝒪 n) (hBb : ∀ i, Bornology.IsBounded (B i : Set (𝔼 n)))
    (hBc : ∀ i, IsConnected (B i : Set (𝔼 n))) (hBβ : ∀ i, section2_has_c1beta_boundary β (B i))
    (r : ℝ) (hr : 0 < r) (rc M : ℝ) (hrc : 0 < rc) (hrcr : rc ≤ r / 4) (hM : 0 < M) :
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
  obtain ⟨C₀, hC₀, hS0⟩ := section2_separated_local_holder hGT hE1 hE2 n hn β hβ0 hβ1 γ₀ hγ₀ B
    hBb hBc hBβ (r / 2) (by linarith)
  obtain ⟨CT, hCT, hTin⟩ := section2_preliminary_inclusion_holder_of_inputs hE1 hE2 n hn β hβ0
    hβ1 γ₀ hγ₀ B hBβ
  exact section2_sep_reg_core_K hGT hV10 hT1 n hn β hβ0 hβ1 γ₀ hγ₀ B hBb hBc hBβ r hr rc M hrc
    hrcr hM C₀ hC₀ hS0 CT hCT hTin

/-- Separated regularity from its parts: the local conormal estimate, the local trace identification, the fixed-shape character and the translation invariance
of the frozen character (all as hypotheses with the exact bodies of the corresponding statements). -/
theorem section2_sep_reg_of_parts (hV10 : gt836_local_conormal_statement)
    (hT1 : section2SepRegLocalTraceProp)
    (hG05 : ∀ (n : ℕ) (β : ℝ≥0) (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
      Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin n))) →
      Section2.section2_has_c1beta_boundary β B →
      ∃ r M : ℝ, Section2.section2_c1beta_boundary_character β r M B)
    (hTr : ∀ (n : ℕ) (β : ℝ≥0) (r M : ℝ) (B D : 𝒪 n) (c : 𝔼 n),
      (D : Set (𝔼 n)) = (fun x => x + c) '' (B : Set (𝔼 n)) →
      section2_c1beta_boundary_character β r M B → section2_c1beta_boundary_character β r M D) :
    section2_separated_local_regularity_statement := by
  intro hGT hE1 hE2 n hn β hβ0 hβ1 γ₀ hγ₀ B hBb hBc hBβ r hr
  have hch := fun i => hG05 n β (B i) (hBb i) (hBβ i)
  choose rB MB hchB using hch
  have hrc : 0 < min (min (rB 0) (rB 1)) (r / 4) :=
    lt_min (lt_min (hchB 0).1 (hchB 1).1) (by linarith)
  have hM : 0 < max (MB 0) (MB 1) := lt_max_of_lt_left (hchB 0).2.1
  have hrB : ∀ j : Fin 2, min (rB 0) (rB 1) ≤ rB j :=
    Fin.forall_fin_two.2 ⟨min_le_left _ _, min_le_right _ _⟩
  have hMB : ∀ j : Fin 2, MB j ≤ max (MB 0) (MB 1) :=
    Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩
  have hchar : ∀ j, section2_c1beta_boundary_character β (min (min (rB 0) (rB 1)) (r / 4))
      (max (MB 0) (MB 1)) (B j) := fun j =>
    section2_sep_reg_character_mono (hchB j) hrc ((min_le_left _ _).trans (hrB j)) (hMB j)
  obtain ⟨C, hC, hcore⟩ := section2_sep_reg_core hGT hE1 hE2 hV10 hT1 n hn β hβ0 hβ1 γ₀ hγ₀ B
    hBb hBc hBβ r hr _ _ hrc (min_le_right _ _) hM
  refine ⟨C, hC, ?_⟩
  intro c D hpl Ω hΩb hΩL hDL hDin hclear hΩc hDc hgap hΩβ γ hγ hγ₀γ k hk φ f hf hfβ u hsol U i
    x₀ hx₀ hball hdisj
  exact hcore c D hpl Ω hΩb hΩL hDL hDin hclear hΩc hDc hgap hΩβ γ hγ hγ₀γ k hk φ f hf hfβ u hsol
    i x₀ hx₀ hball hdisj (hTr n β _ _ (B i) (D i) (c i) (hpl i) (hchar i))

end PaperFormalization.Internal

end
