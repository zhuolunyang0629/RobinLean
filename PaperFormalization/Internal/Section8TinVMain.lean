module

public import PaperFormalization.Internal.Section8StatementsTinV
public import PaperFormalization.Internal.Section8TinsFlux
public import PaperFormalization.Internal.Section8TinsFluxBound
public import PaperFormalization.Internal.Section2InclusionAssemblyFlux
public import PaperFormalization.Internal.Section2InclusionNodesBoundaryData
public import PaperFormalization.Internal.Section2InclusionNodesMeanRestoration
public import PaperFormalization.Internal.Section2InclusionAssemblyGlue
public import PaperFormalization.Internal.Section2InclusionSolSmoothTests

/-! # Section 8: variable inclusion Hölder estimate in the `C¹,β` setting, from the `L∞` bound

`section8_inclusion_holder_c1beta`: the `L∞` bound implies the variable `C¹,β` inclusion Hölder estimate. Same route as the constant-`γ` assembly
`section2_preliminary_inclusion_holder_of_nodes`, with the variable flux (`section8_tins_flux`) and its sup
bound `2/(kᵢ γ₀)‖φ‖∞` (`section8_tins_flux_linf`, from the `L∞` bound); the fixed-shape Neumann–Hölder estimate and the gap
gluing are reused unchanged. Continuity of `γᵢ` on `∂Dᵢ` comes from the Lipschitz premise. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Internal PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- The variable `C¹,β` inclusion Hölder estimate from the `L∞` bound. -/
theorem section8_inclusion_holder_c1beta :
    A52.s8_linf_statement → A52.s8_inclusion_holder_c1beta_statement := by
  intro hLINF hE1 hE2 n hn β hβ_pos hβ_lt γ₀ Λ hγ₀ B hB_c1β
  by_cases hrealized : ∀ i, Bornology.IsBounded (B i : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsConnected (B i : Set (EuclideanSpace ℝ (Fin n)))
  · obtain ⟨A, hA, hFixed⟩ := section2_fixed_shape_pair_estimate hE1 hE2 n hn β hβ_pos hβ_lt B
      (fun i => (hrealized i).1) (fun i => (hrealized i).2) hB_c1β
    have huniform := section2_uniform_constant A hA γ₀ hγ₀
    refine ⟨2 * max (A 0) (A 1) / γ₀, by simpa using huniform.1, ?_⟩
    intro R a D hplacement Ω hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hΩ_domain
      hD_domain hgap hΩ_c1β γ hγ hγ_bounds hγ_lip k hk φ f hf hf_c1β u hsol
    have hγcont : ∀ i, ContinuousOn (γ i) (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) := by
      intro i
      have hL : LipschitzOnWith (Real.toNNReal Λ) (γ i)
          (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        rw [Real.dist_eq, Real.coe_toNNReal']
        exact (hγ_lip i x hx y hy).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
      exact hL.continuousOn
    have hγlow : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), γ₀ ≤ γ i x :=
      fun i x hx => (hγ_bounds i x hx).1
    have hFixedAt := hFixed R a D hplacement
    have hF : eLpNorm φ ∞ (section2_a32_surface Ω) < ⊤ :=
      section2_boundary_data_finite n hn β Ω hΩ_lipschitz φ f hf hf_c1β
    obtain ⟨hLU, hLV⟩ := hLINF n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
      hgap hΩ_domain hD_domain γ hγ k hk φ u hγcont hsol
    have hFluxData := section8_tins_flux n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
      hclearance hgap γ hγ γ₀ hγ₀ hγlow hγcont k hk φ u hsol
    have hFluxBound := section8_tins_flux_linf n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ γ₀ hγ₀ hγlow hγcont k hk φ u hLU hLV
    have hrep : ∀ i : Fin 2, ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContinuousOn v (closure (D i : Set (EuclideanSpace ℝ (Fin n)))) ∧
        v =ᵐ[volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))]
          (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
        Section3.section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n))) v ≤
          ENNReal.ofReal (2 * max (A 0) (A 1) / γ₀ / k i) *
            eLpNorm φ ∞ (section2_a32_surface Ω) := by
      intro i
      obtain ⟨ui, huifst, _, _, hq2, hweak, hmean⟩ := hFluxData i
      have hqTop := section2_flux_memLp_top n (D i) _ (eLpNorm φ ∞ (section2_a32_surface Ω))
        (2 / (k i * γ₀)) hq2 hF (hFluxBound i)
      have htest := section2_h02_smooth_tests n hn (D i) (hΩ_bounded.subset (hD_inside i))
        (hD_lipschitz i) ui _ hq2 hweak
      obtain ⟨v, hvcont, hveq, hvbound⟩ := hFixedAt i ui _ hqTop hmean htest
      refine ⟨v, hvcont, hveq.trans huifst, ?_⟩
      calc
        Section3.section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n))) v ≤
            ENNReal.ofReal (A i) * eLpNorm _ ∞ (section2_a32_surface (D i)) := hvbound
        _ ≤ ENNReal.ofReal (A i) * (ENNReal.ofReal (2 / (k i * γ₀)) *
              eLpNorm φ ∞ (section2_a32_surface Ω)) := by
          gcongr
          exact hFluxBound i
        _ ≤ _ := huniform.2 γ₀ le_rfl k hk (eLpNorm φ ∞ (section2_a32_surface Ω)) i
    obtain ⟨v, hv, hlocal⟩ := section2_inclusion_glue_estimates n β D hgap
      (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ)
      (fun i => ENNReal.ofReal (2 * max (A 0) (A 1) / γ₀ / k i) *
        eLpNorm φ ∞ (section2_a32_surface Ω)) hrep
    exact ⟨v, hv, fun i => ⟨(hlocal i).1, (hlocal i).2⟩⟩
  · refine ⟨1, by norm_num, ?_⟩
    intro R a D hplacement Ω hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hΩ_domain
      hD_domain hgap hΩ_c1β γ hγ hγ_bounds hγ_lip k hk φ f hf hf_c1β u hsol
    exact False.elim (section2_unrealizable_shapes n B hrealized R a D Ω hplacement hΩ_bounded
      hD_inside hD_domain)

end PaperFormalization.Internal

end
