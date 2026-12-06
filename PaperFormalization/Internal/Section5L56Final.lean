module

public import PaperFormalization.Internal.Section5L56Statements
public import PaperFormalization.Internal.Section5L56Statements3
public import PaperFormalization.Internal.Section5L56Statements4
public import PaperFormalization.Internal.Section5L56Statements5
public import PaperFormalization.Internal.Section5UHStatementsFinal
public import PaperFormalization.Internal.Section5UHStatementsFinalInside
public import PaperFormalization.Internal.Section5AffineForcing
public import PaperFormalization.Internal.Section5UHStatementsA3B
public import PaperFormalization.Internal.Section5UHBridgePlacement
public import PaperFormalization.Internal.Section4BoundsGeometry
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section4C2Graph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.Filter.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Lemma 5.6: the physical reduction from its ingredients

`section5_physical_reduction_of_nodes` proves `section5_physical_reduction_of_nodes_statement`
(the forcing package takes the form with the premise `(∀ i, 0 < k i) →`). Constant order:
β from the general clause of Lemma 5.5 at `γ₀ := γ`; for each `Aφ`: Λ from the face data,
`K := Aφ + Λ * C₅ * Aφ`, C₆ from `section5_affine_forcing_bounds` at `K`,
`C₄ := section4BoundsConstant γ M`, `C := C₄ + C₆ + 1`, all fixed before the configuration.
Per configuration: Lemma 5.5 gives `vMinus` with the inclusion bound, the final inclusion
representative gives the continuous `vM`, the face data give `g`, the face-trace clause gives the trace
statement, the local package gives the Section 4 block, `section5_affine_forcing_bounds` the forcing
bounds, and the forcing package (with the configuration's `hk`) the tail. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Arithmetic for the derivative premise of `section5_affine_forcing_bounds`: `Λ · (C₅ / k · Aφ) ≤ (Aφ + Λ C₅ Aφ) / k`. -/
theorem section5_l56_final_amplitude_le (Λ C₅ Aφ k : ℝ) (hAφ : 0 ≤ Aφ) (hk : 0 < k) :
    Λ * (C₅ / k * Aφ) ≤ (Aφ + Λ * C₅ * Aφ) / k := by
  have h1 : Λ * (C₅ / k * Aφ) = (Λ * C₅ * Aφ) / k := by ring
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith) hk.le

/-- Physical Lemma 5.6 from the final inclusion representative, the face data, the face-trace
clause, the local package, the forcing package, the uniform Hölder estimate (Lemma 5.5) and the
Section 2 inclusion-regularity theorem. -/
theorem section5_physical_reduction_of_nodes : section5_physical_reduction_of_nodes_statement := by
  intro hIREP hG hL5 hCA hCB hT55 hTi n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded
    hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ hγ
  have hT0 := (hT55 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω
    hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ hγ).1 γ hγ le_rfl
  obtain ⟨β, hβ, hβσ, C₅, hC₅, hT⟩ := hT0
  refine ⟨β, hβ, hβσ, ?_⟩
  intro Aφ hAφ
  have hG0 := hG n σ β R₀ M hR₀ hβ hβσ hσ_lt hM
  obtain ⟨Λ, hΛ, hGΛ⟩ := hG0
  have hΛC : 0 ≤ Λ * C₅ * Aφ := mul_nonneg (mul_nonneg hΛ hC₅.le) hAφ
  have hK : 0 ≤ Aφ + Λ * C₅ * Aφ := add_nonneg hAφ hΛC
  have hN0 := section5_affine_forcing_bounds (n - 1) R₀ μ γ k₀ (Aφ + Λ * C₅ * Aφ) hR₀ hμ hγ σ β hσ
    hσ_lt hβ hβσ hk₀ hK M hM
  obtain ⟨C₆, hC₆, hN06⟩ := hN0
  have hI0 := hIREP hTi n hn σ β hβ hβσ hσ_lt γ hγ B hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11
    hΩ_lipschitz
  obtain ⟨CI, -, hI⟩ := hI0
  have hC₄ := (section4_bounds_constant_facts γ M hγ hM).1
  refine ⟨section4BoundsConstant γ M + C₆ + 1, by linarith, ?_⟩
  intro Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε a D hplacement hD_lipschitz
    hD_inside hclearance hclearance_one hgap_value U hgap_chart k hk hk_lower SΩ φ f hf hf_c11 u hsol
    hAφeq Vminus phase um Tminus
  -- Lemma 5.5 (general clause at γ₀ = γ): the inclusion function `vMinus` and its C¹,β bound.
  have hT1 := hT Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε a D hplacement hD_lipschitz
    hD_inside hclearance hclearance_one hgap_value hgap_chart k hk hk_lower φ f hf hf_c11 u hsol
  obtain ⟨vPlus, vMinus, -, -, hvMinus_ae, hvMinus_c1, -, hvMinus_bd⟩ := hT1
  -- the final inclusion representative `vM`, continuous on each closure.
  have hI1 := hI R₀ Q (fun i => (h i).val) hfaces ε hε a D hplacement hD_lipschitz hD_inside
    hclearance hgap_value γ hγ le_rfl k hk φ f hf hf_c11 u hsol
  obtain ⟨vM, hvM_ae, hvM_c, hvM_bd, -⟩ := hI1
  have hfacesD := (section5_placement_transport n R₀ ε a Q (fun i => (h i).val) B D hB_domain hfaces
    hplacement).2.1
  have hvM_bd' : ∀ i, ∀ x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))), |vM x| ≤ Aφ := by
    intro i x hx
    have h1 := hvM_bd i x hx
    rwa [hAφeq, ENNReal.toReal_ofReal hAφ] at h1
  have hL : ∀ i, 0 ≤ C₅ / k i * Aφ := fun i => mul_nonneg (div_nonneg hC₅.le (hk i).le) hAφ
  have hvMinus_bd' : ∀ i, Section3.section3SupNorm (D i : Set (EuclideanSpace ℝ (Fin n)))
      (fderiv ℝ vMinus) + Section3.section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n)))
      (fderiv ℝ vMinus) ≤ ENNReal.ofReal (C₅ / k i * Aφ) := by
    intro i
    have h1 := hvMinus_bd i
    rw [hAφeq, ← ENNReal.ofReal_mul (div_nonneg hC₅.le (hk i).le)] at h1
    exact h1
  have hvMvMinus : vM =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)] vMinus :=
    hvM_ae.trans hvMinus_ae.symm
  -- G: the face data.
  have hG1 := hGΛ B hB_domain hB_c2σ Q h hnorms hfaces ε hε a D hplacement vMinus vM
    (fun i => C₅ / k i * Aφ) Aφ hL hvMinus_c1 hvMinus_bd' hvM_c hvMvMinus hvM_bd'
  obtain ⟨hgC1, hgd, hgH, hgS, hg0, hgder⟩ := hG1
  refine ⟨fun i t => vM (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) +
    (h i).val t))), hgd, fun i => ⟨hgC1 i, hgH i, hgS i⟩, ?_, ?_⟩
  · -- (ii) the trace clause.
    exact hL5 n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance ε hε hgap_value u vM
      hvM_c hvM_ae R₀ a Q (fun i => (h i).val) (fun i => (h i).property.continuousOn) hfacesD
  · intro coeff A bTang bNormal gNew
    -- the local package and the Section 4 block with `C₄ = section4BoundsConstant γ M`.
    have hCA1 := hCA n hn γ hγ M hM R₀ hR₀ σ hσ hσ_lt ε hε μ c₁ c₂ hμ hc₁ hc₂ h hgraphs hnorms a Q Ω D
      hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap_value k hk φ u hsol hgap_chart
      hfacesD vM hvM_c hvM_ae (fun i t => vM (a + Q.symm (WithLp.toLp 2 (t,
        (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))) (fun _ _ _ => rfl) A bNormal bTang
    obtain ⟨W, hb, hl, hW, w, hae, hloc, hs4⟩ := hCA1
    -- the forcing bounds with `C₆`.
    have hN1 := hN06 ε hε h (fun i t => vM (a + Q.symm (WithLp.toLp 2 (t,
        (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))) hgd k hk_lower
      (fun i => ⟨(hgraphs.1 i).1, (hgraphs.1 i).2.1⟩) hnorms hquadratic hgC1
      (fun i => (hg0 i).trans (le_add_of_nonneg_right hΛC))
      (fun i => (hgder i).trans (ENNReal.ofReal_le_ofReal
        (section5_l56_final_amplitude_le Λ C₅ Aφ (k i) hAφ (hk i))))
    -- the forcing package (with the configuration's `hk`): the tail.
    have hCB1 := hCB n hn W hb hl a Q ε R₀ γ μ hε hR₀ hγ hμ β (section4BoundsConstant γ M) C₆ h k
      (fun i t => vM (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) +
        (h i).val t)))) gNew w hC₄.le hC₆.le hk (fun i => (hgC1 i).continuousOn) hs4 hN1
      (section4BoundsConstant γ M + C₆ + 1) (by linarith)
    exact ⟨W, hb, hl, hW, w, hae, hloc, hCB1⟩

end PaperFormalization.Internal

end
