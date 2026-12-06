module

public import PaperFormalization.Internal.Section8SetupStatements
public import PaperFormalization.Internal.Section5L56ForcingBall
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Section 8 thin-regime setup: the package form of the reduced equation

`section8_reduced_package_of_red : A52.s8_reduced_package_of_nodes_statement` (pattern
`section5_l56_forcing_package`). From the output `(b, Db, F, G₁, G₂)` of the variable reduced equation: the γ-generic
`section5_l56_reduced_ball_package` at `γ := γ̄` with the forcing `G₁ + (G₂ + c·b)` (`c = Σ(Γᵢ(t)⁻¹ − Γᵢ(0)⁻¹)`,
continuous on the ball, so `c·b` is locally integrable) gives `vbar ∈ H¹(ball)` with `vbar =ᵐ b`, `∇vbar =ᵐ Db`;
the a.e. congruence `section8_reduced_congr_ae` replaces `c·b` by `c·vbar`; `G̃₁ = G₁`, `G̃₂ = G₂`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5
open PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- The reduced-solution predicate only sees the forcing `G` up to a.e. equality on `B`. -/
theorem section8_reduced_congr_ae {d : ℕ} (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (ε μ γ : ℝ) (hε : 0 < ε) (hμ : 0 < μ) (hγ : 0 < γ) (u : ↥(Sobolev.h1_subspace B))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (G G' : EuclideanSpace ℝ (Fin d) → ℝ)
    (hGG : G' =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))] G)
    (h : Section5.section5_is_reduced_solution B ε μ γ hε hμ hγ u F G) :
    Section5.section5_is_reduced_solution B ε μ γ hε hμ hγ u F G' := by
  obtain ⟨hF, hG, htest⟩ := h
  refine ⟨hF, hG.congr hGG.symm, fun ψ hψ hcs hts => ?_⟩
  obtain ⟨i1, i2, i3, i4, heq⟩ := htest ψ hψ hcs hts
  have hm : (fun t => G' t * ψ t) =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))]
      (fun t => G t * ψ t) := by
    filter_upwards [hGG] with t ht
    rw [ht]
  have hm2 : (fun t => (2 * γ⁻¹ * u.val.fst t + G' t) * ψ t) =ᵐ[volume.restrict
      (B : Set (EuclideanSpace ℝ (Fin d)))] (fun t => (2 * γ⁻¹ * u.val.fst t + G t) * ψ t) := by
    filter_upwards [hGG] with t ht
    rw [ht]
  refine ⟨i1, i2, i3, i4.congr hm.symm, ?_⟩
  rw [integral_congr_ae hm2]
  exact heq

/-- The package form of the variable reduced equation. -/
theorem section8_reduced_package_of_red : s8_reduced_package_of_nodes_statement := by
  intro hRED n hn γ₀ Λ hγ₀ M hM
  obtain ⟨C, hC, hREDc⟩ := hRED n hn γ₀ Λ hγ₀ M hM
  refine ⟨C, hC, ?_⟩
  intro R hR σ hσ hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂ h hgeom hnorms a Q
  obtain ⟨W, hb, hl, hW, hRW⟩ := hREDc R hR σ hσ hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂ h hgeom hnorms a Q
  refine ⟨W, hb, hl, hW, ?_⟩
  intro Γ g u hΓ hloc β C' κ₂ hCC' γbar s hG2
  obtain ⟨Y, hY, DV, hVm, hDVm, hVw, B, hB, b, Db, hbm, hDbm, hbw, F, G₁, G₂, hFm, hG₁m, hG₂li, hae,
    htest⟩ := hRW Γ g u hΓ hloc
  have hΓne : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, Γ i t ≠ 0 := fun i t ht =>
    (hγ₀.trans_le ((hΓ i).1 t ht).1).ne'
  have hγ : 0 < γbar := by
    have h0 : 0 < Γ 0 0 := hγ₀.trans_le ((hΓ 0).1 0 (Metric.mem_ball_self hR)).1
    have h1 : 0 < Γ 1 0 := hγ₀.trans_le ((hΓ 1).1 0 (Metric.mem_ball_self hR)).1
    show 0 < 2 / ((Γ 0 0)⁻¹ + (Γ 1 0)⁻¹)
    exact div_pos two_pos (add_pos (inv_pos.2 h0) (inv_pos.2 h1))
  have hcc : ContinuousOn (fun t => (Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹)
      (B : Set (EuclideanSpace ℝ (Fin (n - 1)))) := by
    rw [hB]
    exact ((((hΓ 0).2.1.continuousOn.inv₀ (hΓne 0)).sub continuousOn_const).add
      ((hΓ 1).2.1.continuousOn.inv₀ (hΓne 1))).sub continuousOn_const
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) := by
    rw [hB]
    exact isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hBlc : IsLocallyClosed (B : Set (EuclideanSpace ℝ (Fin (n - 1)))) := B.isOpen.isLocallyClosed
  have hbli : LocallyIntegrableOn b (B : Set (EuclideanSpace ℝ (Fin (n - 1)))) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hbm.integrable one_le_two).locallyIntegrable
  have hcb := hbli.continuousOn_mul hcc hBlc
  have htest' : ∀ ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (B : Set (EuclideanSpace ℝ (Fin (n - 1)))) →
      Integrable (fun t => (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • Db t - F t))
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
      Integrable (fun t => (2 * γbar⁻¹ * b t + G₁ t +
          (G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t)) * ψ t)
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
      (∫ t, (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • Db t - F t)
        ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) +
      (∫ t, (2 * γbar⁻¹ * b t + G₁ t +
          (G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t)) * ψ t
        ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) = 0 := by
    intro ψ h1 h2 h3
    have hfun : (fun t => (2 * γbar⁻¹ * b t + G₁ t +
          (G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t)) * ψ t) =
        (fun t => (2 * γbar⁻¹ * b t + G₁ t + G₂ t +
          ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t) * ψ t) := funext fun t => by ring
    rw [hfun]
    exact htest ψ h1 h2 h3
  obtain ⟨vbar, hvb, hvD, hred⟩ := section5_l56_reduced_ball_package (n - 1) R ε μ γbar hR hε hμ hγ B hB b
    Db F G₁ (fun t => G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t) hbm hDbm hbw hFm hG₁m
    (hG₂li.add hcb) htest'
  rw [hB] at hFm hG₁m hG₂li hae
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine ⟨rfl, ?_⟩
  intro δ X vFlat
  refine ⟨Y, hY, DV, hVm, hDVm, hVw, ?_⟩
  intro ball
  refine ⟨vbar, ?_⟩
  intro v d p e
  refine ⟨hγ, F, G₁, G₂, hFm,
    locallyIntegrableOn_of_locallyIntegrable_restrict (hG₁m.integrable one_le_two).locallyIntegrable,
    hG₂li, ?_, ?_⟩
  · refine section8_reduced_congr_ae _ ε μ γbar hε hμ hγ vbar F _ _ ?_ hred
    filter_upwards [hvb] with t ht
    rw [ht]
    ring
  · filter_upwards [hae, hvb, hvD, ae_restrict_mem measurableSet_ball] with t ht hvbt hvDt htb
    obtain ⟨i1, i2, i3, -, eb, eDb, -, -, eG2, bF, bG1⟩ := ht
    obtain ⟨hn1, hn2⟩ := hG2 t htb
    refine ⟨i1, i2, i3, by rw [hvbt]; exact eb, by rw [hvDt]; exact eDb, ?_, ?_, ?_, ?_⟩
    · rw [hvDt]
      exact bF.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hCC') zero_le)
    · rw [hvbt]
      exact bG1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCC') le_self_add)
    · intro hne
      rw [eG2]
      exact hn1 hne
    · intro heq
      rw [eG2]
      exact hn2 heq

end PaperFormalization.Internal

end
