module

public import PaperFormalization.Internal.Section5UHFinalSteps
public import PaperFormalization.Internal.Section5UHStatementsA4g
public import PaperFormalization.Internal.Section5UHFinalInclusionRep
public import PaperFormalization.Internal.Section5UHFinalThinAux
public import PaperFormalization.Internal.Section5UHFinalThinEst
public import PaperFormalization.Internal.Section5UHFinalThinLocal
public import PaperFormalization.Internal.Section5UHDimensionalReductionExplicit
public import PaperFormalization.Internal.Section5UHGlobalLocal
public import PaperFormalization.Internal.Section5UHVerticalAffine
public import PaperFormalization.Internal.Section5UHGapHolder
public import PaperFormalization.Internal.Section5AffineBridge
public import PaperFormalization.Internal.Section5GraphRebudget
public import PaperFormalization.Internal.Section5UHInclusionNorms
public import PaperFormalization.Internal.NormCharacterization
public import PaperFormalization.Internal.Section5UHGapPaths
public import PaperFormalization.Internal.Section5UHBridgeBoundary
public import PaperFormalization.Internal.Section5UHBridgeC11Datum
public import PaperFormalization.Internal.Section5UHBridgePlacement
public import PaperFormalization.Internal.Section2LinfBound
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Lemma 5.5, general clause, thin branch from the general thin plus-phase estimate

`section5_uh_general_thin_of_nodes (hA4g) : section5_uh_general_thin_statement`. Route:
threshold `η = min (R₀/8) (R₀²/16)`; the general thin plus-phase estimate at `θ = σ` fixes `β_A`; a `C¹`
representative `v` of `u₊` on `U` (from the thick-gap plus-phase estimate at `η = ε`, used only for its
representative); the inclusion Hölder estimate at `σ` gives `vM`; the explicit dimensional reduction gives the
Lipschitz gap chart `W`; the global-to-local Robin statement gives the local Robin problem with datum
`g = vM ∘ face`; the vertical affine datum and affine bridge subtract `A + bₙ xₙ`; the thin plus-phase estimate and the
weighted-gradient Hölder bound give the
`C^{β_A}` bound of `V = v - A - bₙ xₙ` on the quarter gap; the affine part and the lowering `β ≤ β_A` cost a
factor of `diam Ω` (`section5_uh_final_thin_holder`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section5_uh_general_thin_of_nodes (hA4g : thin_plus_phase_general_statement) :
    section5_uh_general_thin_statement := by
  intro h51 hS3 hTi _hTl hgt hN6 _hNeu n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded
    hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ γ hγ hγγ₀
  have hσ1 : σ ≤ 1 := hσ_lt.le
  have hM0 := hM 0
  have hM1 := hM 1
  have hc₂s : 0 < 1 + M 0 + M 1 := by linarith only [hM0, hM1]
  have hA0 := hA4g h51 hS3 hgt n hn γ₀ μ R₀ c₁ σ σ M hμ hR₀ hσ hσ_lt hγ₀ hc₁ hσ hσ_lt hM γ hγ hγγ₀
  obtain ⟨βA, hβA, hβAσ, -, CA, hCA, hA⟩ := hA0
  have hβA1 : βA < 1 := lt_of_le_of_lt hβAσ hσ_lt
  have hinc0 := section5_uh_final_inclusion_rep hTi n hn σ σ hσ le_rfl hσ_lt γ₀ hγ₀ B hB_domain
    hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz
  obtain ⟨CI, hCI, hinc⟩ := hinc0
  have hB120 := section5_vertical_affine_datum (n - 1) R₀ γ₀ σ σ M hR₀ hγ₀ hσ1 hM
  obtain ⟨CB, hCB, hB12⟩ := hB120
  have hB100 := section5_gap_holder_of_weighted_gradient n R₀ c₁ (1 + M 0 + M 1) hR₀ hc₁ hc₂s
  obtain ⟨C10, hC10, hB10⟩ := hB100
  have hDmex : ∃ Dm : ℝ, 1 ≤ Dm ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - y‖ ≤ Dm := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hΩ_bounded
    refine ⟨max 1 C, le_max_left _ _, fun x hx y hy => ?_⟩
    rw [← dist_eq_norm]
    exact (hC hx hy).trans (le_max_right _ _)
  obtain ⟨Dm, hDm1, hDm⟩ := hDmex
  have hDm0 : 0 ≤ Dm := by linarith only [hDm1]
  -- constants (multiples of `K₀ = Aφ`)
  have hcg0 : ∃ cg : ℝ, cg = 1 + CI / k₀ * (2 + M 0 + M 1) := ⟨_, rfl⟩
  obtain ⟨cg, hcg_def⟩ := hcg0
  have hcg : 0 ≤ cg := by rw [hcg_def]; positivity
  have hZm0 : ∃ Zm : ℝ, Zm = R₀ + (1 + M 0 + M 1) * R₀ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Zm, hZm_def⟩ := hZm0
  have hZm : 0 ≤ Zm := by rw [hZm_def]; positivity
  have hcA0 : ∃ cA : ℝ, cA = CB * cg + (1 + cg + cg / γ₀ * Zm) := ⟨_, rfl⟩
  obtain ⟨cA, hcA_def⟩ := hcA0
  have hcA : 0 ≤ cA := by rw [hcA_def]; positivity
  have hE10 : ∃ E1 : ℝ, E1 = C10 * (CA * cA) + cg / γ₀ * Dm := ⟨_, rfl⟩
  obtain ⟨E1, hE1_def⟩ := hE10
  have hE1 : 0 ≤ E1 := by rw [hE1_def]; positivity
  have hCpos : 0 < 1 + Dm * E1 := by
    have := mul_nonneg hDm0 hE1
    linarith only [this]
  refine ⟨min (R₀ / 8) (R₀ ^ 2 / 16), lt_min (by positivity) (by positivity), βA, hβA, hβAσ, ?_⟩
  intro β _hβ hββA
  refine ⟨1 + Dm * E1, hCpos, ?_⟩
  intro Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε hthin a D hplacement hD_lipschitz
    hD_inside hclearance hclearance_one hgap_value U hgap_chart k hk hk_lower SΩ φ f hf hf_c11 u hsol
  have hthin1 : ε < R₀ / 8 := hthin.trans_le (min_le_left _ _)
  have hεR2 : ε ≤ R₀ ^ 2 / 16 := (hthin.trans_le (min_le_right _ _)).le
  have hεR4 : ε < R₀ / 4 := by linarith only [hthin1, hR₀]
  have hgeo := section5_graph_norm_rebudget (n - 1) R₀ c₁ c₂ σ M h hR₀ hM hgraphs hnorms
  have hpl := section5_placement_transport n R₀ ε a Q (fun i => (h i).val) B D hB_domain hfaces hplacement
  obtain ⟨hD_domain, hfacesD, -⟩ := hpl
  have hAφ_lt := (section5_c11_datum_boundary_norm n σ hσ1 Ω hΩ_bounded f hf_c11).2
  have hK₀0 : ∃ K₀ : ℝ,
      K₀ = (section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f).toReal := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀_def⟩ := hK₀0
  have hK₀ : 0 ≤ K₀ := hK₀_def ▸ ENNReal.toReal_nonneg
  have hAφ_eq : section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f = ENNReal.ofReal K₀ := by
    rw [hK₀_def, ENNReal.ofReal_toReal hAφ_lt.ne]
  have hess : eLpNorm φ ∞ SΩ ≤ ENNReal.ofReal K₀ := (section5_ess_sup_le_sup n Ω φ f hf).trans hAφ_eq.le
  have hlinf := section2_linf_bound_of_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ hΩ_domain hD_domain γ hγ k hk φ u hsol
  have hlinfU := hlinf.1
  have hUopen : IsOpen U := Ω.isOpen.sdiff isClosed_closure
  have hUΩ : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := Set.sdiff_subset
  -- a `C¹` representative of the plus phase (thick-gap estimate at `η = ε`; only the representative is used)
  have hN6a := hN6 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain
    hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ ε hε σ hσ le_rfl
  have hN6' := hN6a.choose_spec.2
  have hv0 := hN6' γ hγ hγγ₀ Q h c₂ hc₂ hgraphs hnorms hquadratic hcontact hfaces ε hε
    le_rfl a D hplacement hD_lipschitz hD_inside hclearance hclearance_one hgap_value hgap_chart k hk
    hk_lower φ f hf hf_c11 u hsol
  obtain ⟨v, hv1, hv2, -⟩ := hv0
  have hv_abs : ∀ x ∈ U, |v x| ≤ K₀ :=
    section5_uh_final_abs_le_of_eLpNorm hUopen hv1.continuousOn hv2 hK₀ (hlinfU.trans hess)
  -- the inclusion representative
  have hvM0 := hinc R₀ Q (fun i => (h i).val) hfaces ε hε a D hplacement
    hD_lipschitz hD_inside hclearance hgap_value γ hγ hγγ₀ k hk φ f hf hf_c11 u hsol
  obtain ⟨vM, hvMae, hvMc, hvM_abs0, hvMsemi0⟩ := hvM0
  rw [← hK₀_def] at hvM_abs0 hvMsemi0
  have hvM_abs : ∀ i, ∀ x ∈ closure (D i : Set (EuclideanSpace ℝ (Fin n))), |vM x| ≤ K₀ := fun i =>
    section5_incl_abs_closure (hvMc i) (hvM_abs0 i)
  have hvM_pairs : ∀ i, ∀ x ∈ closure (D i : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ closure (D i : Set (EuclideanSpace ℝ (Fin n))),
        |vM x - vM y| ≤ CI / k₀ * K₀ * ‖x - y‖ ^ (σ : ℝ) := by
    intro i
    refine section5_incl_pairs_closure σ (hvMc i) ?_
    refine section5_incl_pairs_of_holderSeminorm_le σ _ vM _ (by positivity) ?_
    refine (hvMsemi0 i).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hK₀))
    exact div_le_div_of_nonneg_left hCI.le hk₀ (hk_lower i)
  -- the Lipschitz gap chart (explicit dimensional reduction) and the local Robin problem
  have hW0 := section5_dimensional_reduction_explicit n hn γ hγ M hM R₀ hR₀ σ hσ hσ_lt
    ε hε μ c₁ c₂ hμ hc₁ hc₂ h hgraphs hnorms a Q
  obtain ⟨W, hb, hl, hW, -⟩ := hW0
  have hWU : (W : Set (EuclideanSpace ℝ (Fin n))) ⊆ U := by rw [hW]; exact hgap_chart
  have hw0 := section5_global_to_local_robin n hn Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u hsol ε R₀ a Q
    (fun i => (h i).val) hε hR₀ (fun i => (hgraphs.1 i).2.2.continuousOn) hgap_chart hfacesD W hb hl hW
    vM hvMc hvMae
  obtain ⟨w, hwae, hwsol⟩ := hw0
  have hg0' : ∃ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ, g = fun i t =>
      vM (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t))) := ⟨_, rfl⟩
  obtain ⟨g, hg_def⟩ := hg0'
  have hwsol' : section3_is_local_robin_solution n hn W hb hl a Q ε R₀ γ (fun i => (h i).val) g w := by
    rw [hg_def]
    exact hwsol
  have hX : ∀ (t : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ),
      Q (a + Q.symm (WithLp.toLp 2 (t, s)) - a) = WithLp.toLp 2 (t, s) := fun t s => by
    rw [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply]
  have hg : ∀ i, section3HolderNorm σ (Metric.ball 0 R₀) (g i) ≤ ENNReal.ofReal (cg * K₀) := by
    intro i
    rw [hg_def]
    refine (section5_uh_final_face_datum σ hσ1 hc₂s.le hK₀ (by positivity) a Q (h i).val
      (fun t ht t' ht' => section5_uh_graph_lipschitz hgeo hc₂s i ht ht') _ vM ?_ (hvM_abs i)
      (hvM_pairs i)).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by rw [hcg_def]; ring)))
    intro t ht
    refine frontier_subset_closure (hfacesD i ?_)
    show ‖(Q (_ - a)).fst‖ < R₀ ∧ (Q (_ - a)).snd = _
    rw [hX]
    exact ⟨mem_ball_zero_iff.mp ht, rfl⟩
  -- the vertical affine datum and affine bridge (`section5_uh_final_thin_local`): subtract `A + bₙ xₙ`
  have hB12g := hB12 γ ε (cg * K₀) hγγ₀ hε (mul_nonneg hcg hK₀) h g
    (fun i => ⟨(hgraphs.1 i).1, (hgraphs.1 i).2.1⟩) hnorms hg
  obtain ⟨hg0, hAbd, hbbd, hgNew⟩ := hB12g
  have hZmε : ε / 2 + (1 + M 0 + M 1) * R₀ ^ 2 ≤ Zm := by rw [hZm_def]; linarith only [hεR4, hR₀]
  have hvw : v =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hWU hv2) hwae.symm
  have hloc := section5_uh_final_thin_local hn σ hγ₀ hγγ₀ hε hR₀ hc₁ hc₂s hK₀ hcg hCB hZmε hcA_def h hgeo
    a Q W hb hl hW g w hwsol' ((g 0 0 + g 1 0) / 2) ((g 0 0 - g 1 0) / (2 * γ + ε)) hg0 hAbd hbbd hgNew
    v (hv1.mono hWU) hvw (fun x hx => hv_abs x (hWU hx))
  obtain ⟨w', gN, V, hbₙ_abs, hVeq, hw'sol, hVc, hVae, hVb, hgN0, hgNH⟩ := hloc
  -- the thin plus-phase estimate and the weighted-gradient Hölder bound
  have hc0 := hA ε hε hεR4 hεR2 h hgeo hnorms hquadratic a Q W hb hl hW gN w' V (cA * K₀)
    (mul_nonneg hcA hK₀) hw'sol hVc hVae hVb hgN0 hgNH
  obtain ⟨c₀, -, hbounds⟩ := hc0
  have hGsub : section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2) ⊆
      (W : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hW]
    rintro x ⟨hx0, hx1, hx2, hx3, hx4⟩
    exact ⟨hx0, hx1, hx2, hx3, by linarith only [hx4, hR₀]⟩
  have hsemiV := hB10 βA hβA hβA1 ε (CA * (cA * K₀)) c₀ a Q (fun i => (h i).val) V hε
    (mul_nonneg hCA.le (mul_nonneg hcA hK₀)) hgeo ((hVc.differentiableOn one_ne_zero).mono hGsub)
    (fun x hx => (hbounds x hx).2) (fun x hx => (hbounds x hx).1)
  -- the quarter gap in `U`: affine add-back and lowering `β ≤ β_A`
  have hST : section3GapSet U a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4) ⊆
      section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4) :=
    fun x hx => ⟨Set.mem_univ _, hx.2⟩
  have hfin := section5_uh_final_thin_holder a Q hST hVeq hββA hβA1.le hDm1
    (fun x hx y hy => hDm x (hUΩ hx.1) y (hUΩ hy.1))
    (mul_nonneg hC10.le (mul_nonneg hCA.le (mul_nonneg hcA hK₀))) hsemiV hbₙ_abs hK₀
    (fun x hx => hv_abs x hx.1)
  refine ⟨v, hv1, hv2, ?_⟩
  rw [hAφ_eq, ← ENNReal.ofReal_mul hCpos.le]
  refine hfin.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [hE1_def]
  ring

end PaperFormalization.Internal

end
