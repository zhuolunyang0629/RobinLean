module

public import PaperFormalization.Internal.Section5UHStatementsFinalInside
public import PaperFormalization.Internal.Section5UHBridgeBoundary
public import PaperFormalization.Internal.Section5UHBridgeC11Datum
public import PaperFormalization.Internal.Section5UHBridgePlacement
public import PaperFormalization.Internal.Section2LinfBound
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.C11Boundary
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import Mathlib.Tactic.FinCases

/-! # Lemma 5.5: the inclusion-phase representative (Section 2 inclusion Hölder estimate at exponent `β`)

* `section5_uh_final_abs_le_of_ae`, `section5_uh_final_abs_le_of_eLpNorm`: a continuous representative on an
  open set is bounded by an a.e. (resp. `L^∞`) bound.
* `section5_uh_final_inclusion_rep`: given the Section 2 inclusion Hölder estimate (`section2_inclusion_holder_statement`), for the Lemma 5.5 configuration the inclusion phase `u₋`
  has a representative `vM`, continuous on each `closure Dᵢ`, with `|vM| ≤ Aφ` on `Dᵢ` and
  `[vM]_{β, Dᵢ} ≤ C_I / kᵢ · Aφ`, `C_I` chosen before the configuration (by the boundary bridges and the
  `L^∞` bound of the Robin solution). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

/-- A continuous function on an open set that is a.e. bounded in absolute value is bounded there. -/
theorem section5_uh_final_abs_le_of_ae {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g S) {c : ℝ}
    (h : ∀ᵐ x ∂volume.restrict S, |g x| ≤ c) : ∀ x ∈ S, |g x| ≤ c := by
  have heq : Set.EqOn (fun x => min |g x| c) (fun x => |g x|) S :=
    Measure.eqOn_open_of_ae_eq (h.mono fun x hx => min_eq_left hx) hS
      (continuous_min.comp_continuousOn (hg.abs.prodMk continuousOn_const)) hg.abs
  intro x hx
  have h1 : min |g x| c = |g x| := heq hx
  rw [← h1]
  exact min_le_right _ _

/-- A continuous representative on an open set is bounded by an `L^∞` bound of the function it represents. -/
theorem section5_uh_final_abs_le_of_eLpNorm {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {g F : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g S) (hgF : g =ᵐ[volume.restrict S] F)
    {K : ℝ} (hK : 0 ≤ K) (hF : eLpNorm F ∞ (volume.restrict S) ≤ ENNReal.ofReal K) :
    ∀ x ∈ S, |g x| ≤ K := by
  refine section5_uh_final_abs_le_of_ae hS hg ?_
  have hF' : eLpNormEssSup F (volume.restrict S) ≤ ENNReal.ofReal K := eLpNormEssSup_le_eLpNorm_top.trans hF
  filter_upwards [hgF, ae_le_eLpNormEssSup (f := F) (μ := volume.restrict S)] with x hx1 hx2
  rw [hx1, ← Real.norm_eq_abs]
  exact (ENNReal.ofReal_le_ofReal_iff hK).mp ((ofReal_norm (F x)).trans_le (hx2.trans hF'))

theorem section5_uh_final_inclusion_rep
    (hTi : section2_inclusion_holder_statement)
    (n : ℕ) (hn : 2 ≤ n) (σ β : ℝ≥0) (hβ : 0 < β) (hβσ : β ≤ σ) (hσ_lt : σ < 1)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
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
    ∃ CI : ℝ, 0 < CI ∧
    ∀ (R₀ : ℝ) (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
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
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
      (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
      (γ : ℝ) (hγ : 0 < γ), γ₀ ≤ γ →
    ∀ (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i),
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
    ∃ vM : EuclideanSpace ℝ (Fin n) → ℝ,
      vM =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)]
        (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      (∀ i, ContinuousOn vM (closure (D i : Set (EuclideanSpace ℝ (Fin n))))) ∧
      (∀ i, ∀ x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))),
        |vM x| ≤ (section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f).toReal) ∧
      ∀ i, section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n))) vM ≤
        ENNReal.ofReal (CI / k i * (section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f).toReal) := by
  have hβ1 : β < 1 := lt_of_le_of_lt hβσ hσ_lt
  have hB_c1β : ∀ i, section2_has_c1beta_boundary β (B i) := fun i =>
    section5_c2sigma_chart_c1beta_boundary n σ β hβ1.le (B i) (hB_c2σ i)
  have hΩ_c1β : section2_has_c1beta_boundary β Ω := section5_c11_c1beta_boundary n β hβ1.le Ω hΩ_c11
  have hTi0 := hTi n hn β hβ hβ1 γ₀ hγ₀ B hB_c1β
  obtain ⟨CI, hCI, hTi'⟩ := hTi0
  refine ⟨CI, hCI, ?_⟩
  intro R₀ Q h hfaces ε hε a D hplacement hD_lipschitz hD_inside hclearance hgap_value γ hγ hγ_lower
    k hk φ f hf hf_c11 u hsol
  have hpl := section5_placement_transport n R₀ ε a Q h B D hB_domain hfaces hplacement
  obtain ⟨hD_domain, -, hD_rigid⟩ := hpl
  have hdat := section5_c11_datum_boundary_norm n β hβ1.le Ω hΩ_bounded f hf_c11
  obtain ⟨hf_c1β, hAφ_lt⟩ := hdat
  have hAex : ∃ A : ℝ, A = (section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f).toReal :=
    ⟨_, rfl⟩
  obtain ⟨A, hA⟩ := hAex
  rw [← hA]
  have hA0 : 0 ≤ A := hA ▸ ENNReal.toReal_nonneg
  have hAφ_eq : section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f = ENNReal.ofReal A := by
    rw [hA, ENNReal.ofReal_toReal hAφ_lt.ne]
  have hess := (section5_ess_sup_le_sup n Ω φ f hf).trans hAφ_eq.le
  have hvM0 := hTi' (fun _ => LinearIsometryEquiv.refl ℝ _)
    (fun i => a + (if i = 0 then ε / 2 else -ε / 2) •
      Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) D hD_rigid Ω
    hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hΩ_domain hD_domain ⟨ε, hε, hgap_value⟩
    hΩ_c1β γ hγ hγ_lower k hk φ f hf hf_c1β u hsol
  obtain ⟨vM, hvMae, hvM⟩ := hvM0
  have hlinf := section2_linf_bound_of_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ hΩ_domain hD_domain γ hγ k hk φ u hsol
  dsimp only at hlinf
  obtain ⟨-, hlinf⟩ := hlinf
  refine ⟨vM, hvMae, fun i => (hvM i).1, ?_, ?_⟩
  · intro i
    have hDV : (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1 := by
      intro x hx
      fin_cases i
      · exact Or.inl hx
      · exact Or.inr hx
    exact section5_uh_final_abs_le_of_eLpNorm (D i).isOpen ((hvM i).1.mono subset_closure)
      (ae_restrict_of_ae_restrict_of_subset hDV hvMae) hA0
      ((eLpNorm_mono_measure _ (Measure.restrict_mono hDV le_rfl)).trans (hlinf.trans hess))
  · intro i
    refine (hvM i).2.trans ?_
    refine (mul_le_mul_of_nonneg_left hess zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (div_nonneg hCI.le (hk i).le)]

end PaperFormalization.Internal

end
