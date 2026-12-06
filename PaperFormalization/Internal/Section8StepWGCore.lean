module

public import PaperFormalization.Internal.Section8StatementsHelpers
public import PaperFormalization.Internal.Section8StepWGStatements
public import PaperFormalization.Internal.Section8StepWGForcing
public import PaperFormalization.Internal.Section5MainStepW
public import PaperFormalization.Internal.Section5ReducedLinear
public import PaperFormalization.Internal.Section5ReducedLinearAux
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.DefEqTransformations

/-! # STEPW-G (Section 8): the ε-level core

Given the variable package `s8Pkg`, the STEP-W pipeline (fibre facts, pointwise bounds of `μ⁻¹F` and
`μ⁻¹G̃₁`, μ-division, restriction to `ball 0 (R₀/2)`) and the linear corrector S1 with gradient `p`,
the shifted function `vbar − ⟨p, ·⟩` is a weighted reduced input with constant `C C₆ (K + 1) + A`,
provided the remainder `μ⁻¹(G̃₂ + extra) − (2 − 2(μγ̄)⁻¹)⟨p, t⟩` is bounded by `A ‖t‖^{1+σ'−2s}`
(hypothesis `hRem`, proved per mode in `Section8StepWGFirst` / `Section8StepWGCorr`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff
open PaperFormalization PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

open PaperFormalization.Internal.A52

theorem section8_stepwg_core (hS1 : section8_stepwg_linear_corrector_statement)
    {n : ℕ} (hn : 2 ≤ n) {μ R₀ c₁ : ℝ} {σ : ℝ≥0} {M : Fin 2 → ℝ}
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hc₁ : 0 < c₁) (hM : ∀ i, 0 ≤ M i)
    {γbar : ℝ} {β : ℝ≥0} {C₆ K : ℝ} (hC₆ : 0 ≤ C₆) (hK : 0 ≤ K)
    {σ' s : ℝ} (hσ'0 : 0 < σ') (hσ'σ : σ' ≤ σ) (hσ1 : (σ : ℝ) < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    {Aq Cδ Λ C : ℝ} (hAq : 0 < Aq) (hCδd : Cδ = 1 + μ + Aq * R₀ ^ (σ : ℝ))
    (hΛd : Λ = 1 + M 0 + 2 * M 1)
    (hCF : (max μ 1 / μ) * ((Cδ / 2) * R₀ ^ (1 - σ') + Aq * Λ * R₀ ^ ((σ : ℝ) - σ')) ≤ C)
    (hCG : (max μ 1 / μ) * ((Cδ / 2) * R₀ ^ (1 - σ') + R₀ ^ (1 + 2 * s - σ')) ≤ C)
    {ε : ℝ} (hε : 0 < ε) (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (hgeom : Section3.section3_graph_geometry R₀ c₁ (1 + M 0 + M 1) (fun i => (h i).val))
    (hnorm : ∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (he : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      |(h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2| ≤ Aq * ‖t‖ ^ (2 + (σ : ℝ)))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) =
      Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀)
    (w : ↥(Sobolev.h1_subspace W)) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (Γ : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hVC : ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))))
    (hVw : V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (hVbd : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K)
    (hgrad : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
      ‖fderiv ℝ V x‖ ≤ K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-s))
    {κ₂ : ℝ} (hpkg : s8Pkg n hn R₀ μ γbar ε β C₆ κ₂ hμ hε a Q h W w Γ)
    (p : EuclideanSpace ℝ (Fin (n - 1))) (A : ℝ) (hA : 0 ≤ A)
    (hRem : ∀ u G₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      u =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2))]
        (fun t => (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
          (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε))))) →
      (∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2)),
        (μ * γbar ≠ 1 → |G₂ t| ≤ C₆ * ‖t‖ ^ (1 + (β : ℝ))) ∧ (μ * γbar = 1 → |G₂ t| ≤ κ₂ * ‖t‖)) →
      ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2)),
        |μ⁻¹ * (G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * u t) -
          (2 - 2 * (μ * γbar)⁻¹) * inner ℝ p t| ≤ A * ‖t‖ ^ (1 + σ' - 2 * s)) :
    s8WeightedInput n μ R₀ γbar ε hμ hε σ' s (C * C₆ * (K + 1) + A) a Q (fun i => (h i).val) V
      (fun t => inner ℝ p t) := by
  obtain ⟨_hγd, Y, hY, DV, _hvm, hDVm, hDVw, vbar, hγ, F₀, G₁, G₂, hFm, hG1li, hG2li, hred, hpt⟩ :=
    hpkg
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2) ⊆ Metric.ball 0 R₀ :=
    Metric.ball_subset_ball (by linarith)
  have hc₂ : (0 : ℝ) < 1 + M 0 + M 1 := by linarith [hM 0, hM 1]
  have hW' : (W : Set (EuclideanSpace ℝ (Fin n))) = section4FlatteningAnchorW a Q ε R₀ h := hW
  have hY' : (Y : Set (EuclideanSpace ℝ (Fin n))) = section4FlatteningAnchorY Q ε R₀ := hY
  have hDVw' : Sobolev.has_weak_gradient_on Y
      (fun y => w.val.fst (section4FlatteningAnchorX ε h a Q y)) DV := hDVw
  have hFib := section5_stepw_fibre_facts hn hε hR₀ hc₁ hc₂ h hgeom a Q W Y hW' hY' w V hVC hVw
    hVbd hgrad DV hDVw'
  have hdae := section5_rd_dd_aesm Q R₀ ε DV (by rw [← hY]; exact hDVm.aestronglyMeasurable)
  have hmain := section5_stepw_pointwise_ae μ R₀ ε c₁ (1 + M 0 + M 1) K C₆ Aq Cδ Λ C s σ' σ M
    hμ hR₀ hε hc₁ hK hC₆ hM hAq hCδd hΛd (by linarith) hσ'σ hs0 (by linarith) hCF hCG h hgeom
    hnorm he
    (fun t => vbar.val.fst t) (fun t => vbar.val.snd t) F₀ G₁
    (fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd)
    (fun t z => w.val.fst (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z)))))
    (fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst)
    (hpt.mono fun t ht => ⟨ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1⟩)
    (hFib.mono fun t ht htR => (ht htR).mono fun z hz => ⟨hz.2.1, hz.2.2.1, hz.2.2.2⟩)
    hdae
  have hpt2 := ae_restrict_of_ae_restrict_of_subset hsub hpt
  -- the fibre-average identification
  have hXeq : ∀ (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ),
      section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))) =
        a + Q.symm (WithLp.toLp 2
          (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε))) := by
    intro t z
    rw [← section4FlatteningMap_eq_anchorX]
    simp [section4FlatteningMap, section4FlatteningDelta, mul_div_assoc]
  have hFibV : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2))),
      ‖t‖ < R₀ / 2 → ∀ᵐ z ∂(volume.restrict (Set.Ioo (-ε) ε)),
        w.val.fst (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z)))) =
          V (a + Q.symm (WithLp.toLp 2
            (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε)))) :=
    (ae_restrict_of_ae_restrict_of_subset hsub hFib).mono fun t ht htR =>
      (ht htR).mono fun z hz => hz.1.trans (congrArg V (hXeq t z))
  have hubar := section5_rd_w_formula R₀ ε (fun t => vbar.val.fst t) (fun t => vbar.val.fst t)
    (fun t z => w.val.fst (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))))) V
    (fun t z => a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε))))
    (ae_eq_refl _) (hpt2.mono fun t ht => ht.2.2.2.1) hFibV
  -- the remainder bound
  have hrem := hRem (fun t => vbar.val.fst t) G₂ hubar
    (hpt2.mono fun t ht => ⟨ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩)
  -- the reduced equation: μ-division, restriction, subtraction of the corrector
  have hred1 := (section5_reduced_mu_division (n - 1) _ ε μ γbar hε hμ hγ (div_pos hε hμ)
    (mul_pos hμ hγ) vbar F₀ _).1 hred
  obtain ⟨vr, hvr, hvrred⟩ := section5_reduced_solution_restrict_ball (n - 1) R₀ (R₀ / 2) (ε / μ)
    (μ * γbar) (by linarith) (div_pos hε hμ) (mul_pos hμ hγ) vbar _ _ hred1
  obtain ⟨L, hLfst, hLred⟩ := hS1 (n - 1) (R₀ / 2) (ε / μ) (μ * γbar) (div_pos hε hμ)
    (mul_pos hμ hγ) p (by linarith)
  have hlin := section5_reduced_linear (n - 1) _ (ε / μ) 1 (μ * γbar) (div_pos hε hμ) zero_lt_one
    (mul_pos hμ hγ) vr L _ _ _ _ 1 (-1) hvrred hLred
  have hvbred := section8_stepwg_reduced_congr (F' := fun t => μ⁻¹ • F₀ t)
    (G' := fun t => μ⁻¹ * G₁ t + (μ⁻¹ * (G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) *
        vbar.val.fst t) - (2 - 2 * (μ * γbar)⁻¹) * inner ℝ p t))
    (funext fun t => by simp) (funext fun t => by beta_reduce; ring) hlin
  -- the first component of the shifted function
  have hvbf := section5_rd_w_formula R₀ ε (fun t => vbar.val.fst t) (fun t => vr.val.fst t)
    (fun t z => w.val.fst (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))))) V
    (fun t z => a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε))))
    hvr (hpt2.mono fun t ht => ht.2.2.2.1) hFibV
  have hfst := (section5_reduced_linear_first_coordinate (n - 1) _ vr L 1 (-1)).trans
    (show (fun t => 1 * vr.val.fst t + (-1) * L.val.fst t) =ᵐ[volume.restrict
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2))]
      (fun t => (2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε))))) -
        inner ℝ p t) by
      filter_upwards [hvbf, hLfst] with t h2 h3
      linear_combination h2 - h3)
  -- measurability and the bounds of the forcing
  have hmono : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2)) ≤
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀) :=
    Measure.restrict_mono hsub le_rfl
  have hGtot : AEStronglyMeasurable (fun t => G₁ t + G₂ t +
      ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * vbar.val.fst t)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀)) :=
    hred.2.1.aestronglyMeasurable
  have hinner : Continuous (fun t : EuclideanSpace ℝ (Fin (n - 1)) => inner ℝ p t) :=
    continuous_const.inner continuous_id
  have hGae : AEStronglyMeasurable (fun t => μ⁻¹ * G₁ t + (μ⁻¹ * (G₂ t +
      ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * vbar.val.fst t) -
      (2 - 2 * (μ * γbar)⁻¹) * inner ℝ p t))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀)) := by
    have h1 := (hGtot.const_mul μ⁻¹).sub
      ((continuous_const.mul hinner : Continuous fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
        (2 - 2 * (μ * γbar)⁻¹) * inner ℝ p t).aestronglyMeasurable (μ := volume.restrict
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀)))
    refine h1.congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply, Pi.mul_apply]; ring
  have hrem' : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀)),
      ‖t‖ < R₀ / 2 → |μ⁻¹ * (G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) *
        vbar.val.fst t) - (2 - 2 * (μ * γbar)⁻¹) * inner ℝ p t| ≤ A * ‖t‖ ^ (1 + σ' - 2 * s) := by
    have h1 := (ae_restrict_iff' measurableSet_ball).1 hrem
    refine ae_restrict_of_ae (h1.mono fun t ht htR => ht ?_)
    simpa using htR
  have hwF := section5_stepw_weightedNorm_le R₀ (ε / μ) σ' s (C * C₆ * (K + 1)) hR₀
    (div_pos hε hμ) (fun t => μ⁻¹ • F₀ t) (hFm.aestronglyMeasurable.const_smul μ⁻¹)
    (hmain.mono fun t ht htR ht0 => ((ht htR).1 ht0).1)
  have hGb := section8_stepwg_G_bounds hR₀ hμ hε hσ'0 hs1 hA G₁ _ hGae
    (hmain.mono fun t ht htR => ⟨fun ht0 => ((ht htR).1 ht0).2, (ht htR).2⟩) hrem'
  unfold s8WeightedInput
  intro B'
  exact ⟨hγ, _, fun t => μ⁻¹ • F₀ t, _, hfst, hvbred, (hFm.const_smul μ⁻¹).mono_measure hmono,
    hGb.1, hwF.trans (ENNReal.ofReal_le_ofReal (by linarith)), hGb.2⟩

end PaperFormalization.Internal

end
