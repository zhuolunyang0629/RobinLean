module

public import PaperFormalization.Internal.Section2LocalRegularityOfInputsStatement
public import PaperFormalization.Internal.Section5UHStatementsA3B
import PaperFormalization.Internal.Section5UHBridgeBoundary
import PaperFormalization.Internal.Section5UHBridgeC11Datum
import PaperFormalization.Internal.Section5UHBridgePlacement
import PaperFormalization.Internal.Section2LinfBound
import PaperFormalization.Internal.NormCharacterization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Face step of Lemma 5.5: the exterior representative from local regularity

The local regularity estimate (`section2_local_regularity_statement`) at exponent `β`, `ρ₀ = 1` (from `hclearance_one`), `δ = 1/4`,
with the boundary and placement bridges (as in `section5_uh_final_inclusion_rep`) and
`section2_linf_bound_of_robin_solution`: a representative `v` of `u₊`, differentiable on `U`, with
`|v| ≤ A` on `U` and `‖Dv‖ ≤ C_T A` on `N_{1/4} \ G(R₀/8)`, `A = sup_{∂Ω} |f|`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

/-- A continuous function on an open set that is a.e. bounded in absolute value is bounded there
(a copy of `section5_uh_final_abs_le_of_ae`). -/
theorem section5_uh_face_abs_le_of_ae {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g S) {c : ℝ}
    (h : ∀ᵐ x ∂volume.restrict S, |g x| ≤ c) : ∀ x ∈ S, |g x| ≤ c := by
  have heq : Set.EqOn (fun x => min |g x| c) (fun x => |g x|) S :=
    Measure.eqOn_open_of_ae_eq (h.mono fun x hx => min_eq_left hx) hS
      (continuous_min.comp_continuousOn (hg.abs.prodMk continuousOn_const)) hg.abs
  intro x hx
  have h1 : min |g x| c = |g x| := heq hx
  rw [← h1]
  exact min_le_right _ _

/-- A continuous representative on an open set is bounded by an `L^∞` bound of the function it represents
(a copy of `section5_uh_final_abs_le_of_eLpNorm`). -/
theorem section5_uh_face_abs_le_of_eLpNorm {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {g F : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g S) (hgF : g =ᵐ[volume.restrict S] F)
    {K : ℝ} (hK : 0 ≤ K) (hF : eLpNorm F ∞ (volume.restrict S) ≤ ENNReal.ofReal K) :
    ∀ x ∈ S, |g x| ≤ K := by
  refine section5_uh_face_abs_le_of_ae hS hg ?_
  have hF' : eLpNormEssSup F (volume.restrict S) ≤ ENNReal.ofReal K := eLpNormEssSup_le_eLpNorm_top.trans hF
  filter_upwards [hgF, ae_le_eLpNormEssSup (f := F) (μ := volume.restrict S)] with x hx1 hx2
  rw [hx1, ← Real.norm_eq_abs]
  exact (ENNReal.ofReal_le_ofReal_iff hK).mp ((ofReal_norm_eq_enorm (F x)).trans_le (hx2.trans hF'))

theorem section5_uh_face_tlocal (hTL : section2_local_regularity_statement)
    (n : ℕ) (hn : 2 ≤ n) (σ β : ℝ≥0) (hβ : 0 < β) (hβσ : β ≤ σ) (hσ_lt : σ < 1)
    (γ₀ k₀ R₀ : ℝ) (hγ₀ : 0 < γ₀) (hk₀ : 0 < k₀) (hR₀ : 0 < R₀)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_bounded : ∀ i, Bornology.IsBounded (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_domain : ∀ i, IsConnected (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_c2σ : ∀ i, ∀ x ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (B i : Set (EuclideanSpace ℝ (Fin n))) ↔ q.val y < z))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_domain : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_c11 : Geometry.has_c11_boundary Ω)
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω) :
    ∃ CT : ℝ, 0 < CT ∧
    ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (c₁ c₂ : ℝ), 0 < c₁ → 0 < c₂ →
    Section3.section3_graph_geometry R₀ c₁ c₂ h →
    closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0} →
    (∀ i, Section3.section3Graph 0 Q 0 R₀ h i ⊆ frontier (B i : Set (EuclideanSpace ℝ (Fin n)))) →
    ∀ (ε : ℝ) (hε : 0 < ε) (a : EuclideanSpace ℝ (Fin n))
      (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
    (∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) ''
          (B i : Set (EuclideanSpace ℝ (Fin n)))) →
    ∀ (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
      (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
      (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y),
    (∃ ρ : ℝ, 1 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y) →
    ∀ (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
      (γ : ℝ) (hγ : 0 < γ), γ₀ ≤ γ →
    ∀ (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i), (∀ i, k₀ ≤ k i) →
    ∀ (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
      (f : EuclideanSpace ℝ (Fin n) → ℝ),
    f =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))] (φ : EuclideanSpace ℝ (Fin n) → ℝ) →
    (∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ O ∧
      ContDiffOn ℝ 1 f O ∧ ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ f) O) →
    ∀ (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
    Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u →
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) \
          closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), DifferentiableAt ℝ v x) ∧
      v =ᵐ[volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
          closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) \
          closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        |v x| ≤ (section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f).toReal) ∧
      ∀ x ∈ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) \
            closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) |
            Metric.infDist x ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) < 1 / 4} \
          Section3.section3GapSet ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
            closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) a Q ε R₀ h 0 (R₀ / 8),
        ‖fderiv ℝ v x‖ ≤ CT * (section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f).toReal := by
  have hβ1 : β < 1 := lt_of_le_of_lt hβσ hσ_lt
  have hB_c1β : ∀ i, section2_has_c1beta_boundary β (B i) := fun i =>
    section5_c2sigma_chart_c1beta_boundary n σ β hβ1.le (B i) (hB_c2σ i)
  have hΩ_c1β : section2_has_c1beta_boundary β Ω := section5_c11_c1beta_boundary n β hβ1.le Ω hΩ_c11
  obtain ⟨C, hC, hTL'⟩ := hTL n hn β hβ hβ1 γ₀ hγ₀ R₀ hR₀ B hB_bounded hB_domain hB_c1β 1 (1 / 4)
    one_pos (by norm_num) (by norm_num)
  refine ⟨C * (1 + 2 / k₀), by positivity, ?_⟩
  intro Q h c₁ c₂ hc₁ hc₂ hgraphs hcontact hfaces ε hε a D hplacement hD_lipschitz hD_inside hclearance
    hclearance_one hgap_value γ hγ hγ_lower k hk hk_lower φ f hf hf_c11 u hsol
  have hD_domain := (section5_placement_transport n R₀ ε a Q h B D hB_domain hfaces hplacement).1
  have hdat := section5_c11_datum_boundary_norm n β hβ1.le Ω hΩ_bounded f hf_c11
  have hunif : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), (1 : ℝ) ≤ dist x y := fun x hx y hy =>
    hclearance_one.choose_spec.1.le.trans (hclearance_one.choose_spec.2 x hx y hy)
  have H := hTL' Q h c₁ c₂ hc₁ hc₂ hgraphs hcontact hfaces ε hε a D hplacement Ω hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hΩ_domain hD_domain hgap_value hΩ_c1β hunif γ hγ hγ_lower k hk φ f hf
    hdat.1 u hsol
  dsimp only at H
  set A : ℝ := (section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f).toReal with hA
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hAφ_eq : section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f = ENNReal.ofReal A := by
    rw [hA, ENNReal.ofReal_toReal hdat.2.ne]
  have hess := (section5_ess_sup_le_sup n Ω φ f hf).trans hAφ_eq.le
  have hlinf0 := section2_linf_bound_of_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ hΩ_domain hD_domain γ hγ k hk φ u hsol
  dsimp only at hlinf0
  have hlinf := hlinf0.1
  have hU : IsOpen ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) := Ω.isOpen.sdiff isClosed_closure
  have hspec := H.choose_spec.choose_spec
  refine ⟨H.choose, H.choose_spec.choose, hspec.2.1,
    section5_uh_face_abs_le_of_eLpNorm hU hspec.1.continuousOn hspec.2.1 hA0 (hlinf.trans hess), ?_⟩
  have hk' : 1 + 1 / k 0 + 1 / k 1 ≤ 1 + 2 / k₀ := by
    have h0 : 1 / k 0 ≤ 1 / k₀ := one_div_le_one_div_of_le hk₀ (hk_lower 0)
    have h1 : 1 / k 1 ≤ 1 / k₀ := one_div_le_one_div_of_le hk₀ (hk_lower 1)
    have : 2 / k₀ = 1 / k₀ + 1 / k₀ := by ring
    linarith
  have hsup : section3SupNorm ({x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) |
        Metric.infDist x ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) < 1 / 4} \
      Section3.section3GapSet ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) a Q ε R₀ h 0 (R₀ / 8))
      (fderiv ℝ H.choose) ≤ ENNReal.ofReal (C * (1 + 2 / k₀) * A) := by
    refine le_trans ?_ (hspec.2.2.trans ((mul_le_mul' le_rfl hess).trans ?_))
    · unfold section2C1BetaNorm
      exact le_add_self.trans le_self_add
    · have hk0 := hk 0
      have hk1 := hk 1
      rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ C * (1 + 1 / k 0 + 1 / k 1) by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk' hC.le) hA0)
  intro x hx
  exact (section3SupNorm_le_iff _ _ _ (by positivity)).1 hsup x hx

end PaperFormalization.Internal
