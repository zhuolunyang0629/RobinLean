module

public import PaperFormalization.Internal.Section8StatementsTop
public import PaperFormalization.Internal.Section8TinsFlux
public import PaperFormalization.Internal.Section8TinsFluxBound
public import PaperFormalization.Internal.Section2InclusionAssemblyFlux
public import PaperFormalization.Internal.Section2InclusionNodesBoundaryData
public import PaperFormalization.Internal.Section2InclusionNodesMeanRestoration
public import PaperFormalization.Internal.Section2InclusionAssemblyGlue
public import PaperFormalization.Internal.Section2InclusionSolSmoothTests
import PaperFormalization.Internal.Section5UHBridgeBoundary

/-! # Section 8: variable inclusion Hölder estimate, implication form

`section8_inclusion_holder_of_nodes`: the `L∞` bound and bonding imply the variable inclusion Hölder estimate. The route is that of the constant-`γ` chain
`section2_preliminary_inclusion_holder_of_nodes` with the flux `(T⁺u − T⁻u)/(kᵢ γᵢ(x))`: the variable flux
(`section8_tins_flux`), its sup bound `2/(kᵢ γ₀) ‖φ‖∞` from the `L∞` bound (`section8_tins_flux_linf`), the fixed-shape
Neumann–Hölder estimate and the gap glueing are reused unchanged. The bonding statement supplies `γ₀ ≤ γᵢ ≤ Λ` and continuity
of `γᵢ` on `∂Dᵢ`. The Hölder exponent is `β = 1/2`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5 PaperFormalization.Internal

/-- A continuous-on-the-frontier representative makes the boundary datum essentially bounded. -/
theorem section8_tins_boundary_finite (n : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (φ : Lp ℝ 2 (section2_a32_surface Ω)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : f =ᵐ[section2_a32_surface Ω] (φ : EuclideanSpace ℝ (Fin n) → ℝ))
    (hcont : ContinuousOn f (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    eLpNorm φ ∞ (section2_a32_surface Ω) < ⊤ := by
  have hcpt : IsCompact (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hΩb.closure.subset frontier_subset_closure)
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hcont
  have hbd : ∀ᵐ x ∂section2_a32_surface Ω, ‖(φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ C := by
    filter_upwards [hf, ae_restrict_mem isClosed_frontier.measurableSet] with x hx hxm
    rw [← hx]
    exact hC x hxm
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable φ)]
  exact eLpNormEssSup_lt_top_of_ae_bound hbd

/-- Implication form: the `L∞` bound and bonding imply the variable inclusion Hölder bound. -/
theorem section8_inclusion_holder_of_nodes :
    A52.s8_linf_statement → A52.s8_bonding_faces_statement → A52.s8_inclusion_holder_statement := by
  intro hLINF hBOND hE1 hE2 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain
    hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ g hg_lower hg_c11
  intro γbar
  have hβpos : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hβlt : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hB1 : ∀ i, section2_has_c1beta_boundary (1 / 2 : ℝ≥0) (B i) := fun i =>
    section5_c2sigma_chart_c1beta_boundary n σ (1 / 2) hβlt.le (B i) (hB_c2σ i)
  obtain ⟨A, hA, hFixed⟩ := section2_fixed_shape_pair_estimate hE1 hE2 n hn (1 / 2) hβpos hβlt B
    hB_bounded hB_domain hB1
  obtain ⟨Λ, hΛ, hbond⟩ := hBOND n hn σ hσ hσ_lt R₀ c₁ hR₀ hc₁ M hM B hB_bounded γ₀ hγ₀ g
    hg_lower hg_c11
  have huniform := section2_uniform_constant A hA γ₀ hγ₀
  refine ⟨1 / 2, hβpos, hβlt, 2 * max (A 0) (A 1) / γ₀, by simpa using huniform.1, ?_⟩
  intro Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hε_small a D hplacement
    hD_lipschitz hD_inside hclearance hclearance_one hgap_value U hgap_chart k hk hk_lower γ hγ_ref
    hγ SΩ φ f hf hf_c11 u hsol
  obtain ⟨_, _, hγbd, hγcont, _⟩ := hbond Q h c₂ hc₂ hgraphs hnorms hfaces ε hε a D hplacement γ
    hγ_ref
  have hgap : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), η ≤ dist x y := ⟨ε, hε, hgap_value⟩
  -- placement as a rigid motion
  have hplace' : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => (fun _ : Fin 2 => LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) i x +
        (fun i : Fin 2 => a + (if i = 0 then ε / 2 else -ε / 2) •
          Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) i) ''
        (B i : Set (EuclideanSpace ℝ (Fin n))) := by
    intro i
    rw [hplacement i]
    congr 1
    funext x
    simp only [LinearIsometryEquiv.coe_refl, id_eq]
    abel
  have hD_domain : ∀ i, IsConnected (D i : Set (EuclideanSpace ℝ (Fin n))) := by
    intro i
    rw [hplacement i]
    exact (hB_domain i).image _ (by fun_prop)
  have hLinf := hLINF n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
    hΩ_domain hD_domain γ hγ k hk φ u hγcont hsol
  obtain ⟨hLU, hLV⟩ := hLinf
  have hfcont : ContinuousOn f (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    obtain ⟨O, _, hO, hfO, _⟩ := hf_c11
    exact (hfO.continuousOn).mono hO
  have hF : eLpNorm φ ∞ SΩ < ⊤ := section8_tins_boundary_finite n Ω hΩ_bounded φ f hf hfcont
  have hγlow : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), γ₀ ≤ γ i x :=
    fun i x hx => (hγbd i x hx).1
  have hFixedAt := hFixed (fun _ => LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
    (fun i : Fin 2 => a + (if i = 0 then ε / 2 else -ε / 2) •
      Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) D hplace'
  have hFluxData := section8_tins_flux n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
    hclearance hgap γ hγ γ₀ hγ₀ hγlow hγcont k hk φ u hsol
  have hFluxBound := section8_tins_flux_linf n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap γ γ₀ hγ₀ hγlow hγcont k hk φ u hLU hLV
  have hrep : ∀ i : Fin 2, ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn v (closure (D i : Set (EuclideanSpace ℝ (Fin n)))) ∧
      v =ᵐ[volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))]
        (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      Section3.section3HolderSeminorm (1 / 2 : ℝ≥0) (D i : Set (EuclideanSpace ℝ (Fin n))) v ≤
        ENNReal.ofReal (2 * max (A 0) (A 1) / γ₀ / k i) * eLpNorm φ ∞ SΩ := by
    intro i
    obtain ⟨ui, huifst, _, _, hq2, hweak, hmean⟩ := hFluxData i
    have hqTop := section2_flux_memLp_top n (D i) _ (eLpNorm φ ∞ SΩ)
      (2 / (k i * γ₀)) hq2 hF (hFluxBound i)
    have htest := section2_h02_smooth_tests n hn (D i) (hΩ_bounded.subset (hD_inside i))
      (hD_lipschitz i) ui _ hq2 hweak
    obtain ⟨v, hvcont, hveq, hvbound⟩ := hFixedAt i ui _ hqTop hmean htest
    refine ⟨v, hvcont, hveq.trans huifst, ?_⟩
    calc
      Section3.section3HolderSeminorm (1 / 2 : ℝ≥0) (D i : Set (EuclideanSpace ℝ (Fin n))) v ≤
          ENNReal.ofReal (A i) * eLpNorm _ ∞ (section2_a32_surface (D i)) := hvbound
      _ ≤ ENNReal.ofReal (A i) * (ENNReal.ofReal (2 / (k i * γ₀)) * eLpNorm φ ∞ SΩ) := by
        gcongr
        exact hFluxBound i
      _ ≤ _ := huniform.2 γ₀ le_rfl k hk (eLpNorm φ ∞ SΩ) i
  obtain ⟨v, hv, hlocal⟩ := section2_inclusion_glue_estimates n (1 / 2) D hgap
    (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ)
    (fun i => ENNReal.ofReal (2 * max (A 0) (A 1) / γ₀ / k i) * eLpNorm φ ∞ SΩ) hrep
  exact ⟨v, hv, fun i => ⟨(hlocal i).1, (hlocal i).2⟩⟩

end PaperFormalization.Internal

end
