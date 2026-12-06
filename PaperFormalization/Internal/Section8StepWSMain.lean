module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import PaperFormalization.Internal.Section8StatementsIter
public import PaperFormalization.Internal.Section8StepWSExtra
public import PaperFormalization.Internal.Section8StepWSOdd
public import PaperFormalization.Internal.Section4FlatteningAnchor
public import PaperFormalization.Internal.Section5QuadraticRemainder
public import PaperFormalization.Internal.Section5ReducedScaling
public import PaperFormalization.Internal.Section5ReducedDecayOfInputsRestrict
public import PaperFormalization.Internal.Section5UHReducedTransport
public import PaperFormalization.Internal.Section5UHReducedPackage
public import PaperFormalization.Internal.Section5MainStepWFibre
public import PaperFormalization.Internal.Section5MainStepWAe
public import PaperFormalization.Internal.Section5WeightedAdd

/-! # STEPW-S (Section 8): the weighted symmetric producer, modulo the oddness sub-contract

`section8_weighted_symmetric_of_odd : s8_stepws_oddness_statement → s8_weighted_symmetric_statement`.
Copy of `section5_main_reduced_weighted` with the variable package `s8Pkg`; the extra forcing
`(Γ₀(t)⁻¹ − Γ₀(0)⁻¹ + Γ₁(t)⁻¹ − Γ₁(0)⁻¹) vbar(t)` is bounded by `(2K/γ₀²)‖t‖ · |vbar t|` with
`|vbar| ≤ K` (regime `σ' ≤ 2s`) or the oddness bound (regime `2s < σ'`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff
open PaperFormalization PaperFormalization.Section4 PaperFormalization.Section5
  PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

theorem section8_weighted_symmetric_of_odd (hOdd : s8_stepws_oddness_statement) :
    s8_weighted_symmetric_statement := by
  intro n hn μ R₀ c₁ σ M hμ hR₀ hσ hσ1 hc₁ hM γ₀ γbar β C₆ K hγ₀ hβ hC₆ hK σ' s hσ'0 hσ'σ hs0 hs1
    hres1 hres2
  obtain ⟨Aq, hAq, hAqp⟩ := section5_quadratic_remainder_uniform (n - 1) R₀ μ hR₀ hμ σ hσ hσ1 M hM
  obtain ⟨C, Cδ, Λ, hC, hCδd, hΛd, hCF, hCG⟩ :=
    section5_stepw_const_exists μ R₀ Aq (σ : ℝ) σ' s M hμ hR₀ hAq hM
  have hσ1r : (σ : ℝ) < 1 := by exact_mod_cast hσ1
  obtain ⟨Co, hCo0, hCo⟩ : ∃ Co : ℝ, 0 ≤ Co ∧ (s < 1 / 2 → s8_stepws_odd_at n R₀ c₁ σ M K s Co) := by
    by_cases hs : s < 1 / 2
    · obtain ⟨Co, h0, h1⟩ := hOdd n hn R₀ c₁ σ M hR₀ hσ hσ1 hc₁ hM K s hK hs0 hs
      exact ⟨Co, h0.le, fun _ => h1⟩
    · exact ⟨0, le_rfl, fun h => absurd h hs⟩
  have hR2 : (0 : ℝ) < R₀ / 2 := by positivity
  have hmin : 0 < min μ 1 := lt_min hμ one_pos
  have hr1 := Real.rpow_pos_of_pos hR2 ((β : ℝ) - σ' + 2 * s)
  have hr2 := Real.rpow_pos_of_pos hR2 (0 - σ' + 2 * s)
  have hr3 := Real.rpow_pos_of_pos hmin (-s)
  have hr4 := Real.rpow_pos_of_pos hR₀ (1 - σ')
  have hKγ : 0 ≤ 2 * K / γ₀ ^ 2 := by positivity
  have hA₁ : 0 ≤ 2 * K / γ₀ ^ 2 * K := by positivity
  have hA₂ : 0 ≤ 2 * K / γ₀ ^ 2 * (Co * K) := by positivity
  have hXf : 0 ≤ C * C₆ * (K + 1) := by positivity
  have hBg : 0 ≤ μ⁻¹ * C₆ * (R₀ / 2) ^ ((β : ℝ) - σ' + 2 * s) +
      μ⁻¹ * K * (R₀ / 2) ^ (0 - σ' + 2 * s) := by positivity
  have hBe : 0 ≤ μ⁻¹ * (2 * K / γ₀ ^ 2 * K) * (R₀ / 2) ^ (0 - σ' + 2 * s) +
      μ⁻¹ * (2 * K / γ₀ ^ 2 * (Co * K)) * (min μ 1) ^ (-s) * R₀ ^ (1 - σ') := by positivity
  refine ⟨C * C₆ * (K + 1) + (μ⁻¹ * C₆ * (R₀ / 2) ^ ((β : ℝ) - σ' + 2 * s) +
      μ⁻¹ * K * (R₀ / 2) ^ (0 - σ' + 2 * s)) +
      (μ⁻¹ * (2 * K / γ₀ ^ 2 * K) * (R₀ / 2) ^ (0 - σ' + 2 * s) +
      μ⁻¹ * (2 * K / γ₀ ^ 2 * (Co * K)) * (min μ 1) ^ (-s) * R₀ ^ (1 - σ')), by positivity, ?_⟩
  intro ε hε hεR h hgeom hnorm hgap a Q W hW w V Γ hbond hVC hVw hVbd hgrad κ₂ hκ0 hκK hpkg j hhj hVodd
  obtain ⟨hγeq, Y, hY, DV, _hvm, hDVm, hDVw, vbar, hγ, F₀, G₁, G₂, hFm, hG1li, hG2li, hred, hpt⟩ :=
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
    hnorm (fun t ht => (hAqp h hnorm hgap t ht).1)
    (fun t => vbar.val.fst t) (fun t => vbar.val.snd t) F₀ G₁
    (fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd)
    (fun t z => w.val.fst (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z)))))
    (fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst)
    (hpt.mono fun t ht => ⟨ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1⟩)
    (hFib.mono fun t ht htR => (ht htR).mono fun z hz => ⟨hz.2.1, hz.2.2.1, hz.2.2.2⟩)
    hdae
  have hFae : AEStronglyMeasurable (fun t => μ⁻¹ • F₀ t)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀)) :=
    hFm.aestronglyMeasurable.const_smul μ⁻¹
  have hG1ae : AEStronglyMeasurable (fun t => μ⁻¹ * G₁ t)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀)) :=
    hG1li.aestronglyMeasurable.const_mul μ⁻¹
  have hwF := section5_stepw_weightedNorm_le R₀ (ε / μ) σ' s (C * C₆ * (K + 1)) hR₀
    (div_pos hε hμ) (fun t => μ⁻¹ • F₀ t) hFae
    (hmain.mono fun t ht htR ht0 => ((ht htR).1 ht0).1)
  have hwG1 := section5_stepw_weightedNorm_le R₀ (ε / μ) (σ' - 1) s (C * C₆ * (K + 1)) hR₀
    (div_pos hε hμ) (fun t => μ⁻¹ * G₁ t) hG1ae
    (hmain.mono fun t ht htR ht0 => ((ht htR).1 ht0).2)
  have : IsFiniteMeasure (volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hmono : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2)) ≤
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀) :=
    Measure.restrict_mono hsub le_rfl
  have hball : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2))),
      ‖t‖ < R₀ / 2 := by
    filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin (n - 1))))
      (ε := R₀ / 2))] with t ht
    simpa using ht
  have hpt2 := ae_restrict_of_ae_restrict_of_subset hsub hpt
  have hFmem : MemLp (fun t => μ⁻¹ • F₀ t) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2))) :=
    (hFm.const_smul μ⁻¹).mono_measure hmono
  have hG1mem : MemLp (fun t => μ⁻¹ * G₁ t) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2))) := by
    refine MemLp.of_bound (hG1ae.mono_measure hmono)
      (μ⁻¹ * (C₆ * (K + 1) * (Cδ / 2) * (1 + (ε + R₀ ^ 2)) + C₆ * (K + 1) * R₀ ^ 2)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hmain, hball] with t ht htR
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hμ)]
    exact mul_le_mul_of_nonneg_left (ht htR).2 (inv_pos.2 hμ).le
  have hG2m0 : AEStronglyMeasurable G₂
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀)) :=
    hG2li.aestronglyMeasurable
  have hG2mem : MemLp (fun t => μ⁻¹ * G₂ t) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2))) := by
    refine MemLp.of_bound ((hG2m0.const_mul μ⁻¹).mono_measure hmono)
      (μ⁻¹ * (C₆ * R₀ ^ (1 + (β : ℝ)) + |κ₂| * R₀)) ?_
    filter_upwards [hpt2, hball] with t ht htR
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hμ)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hμ).le
    by_cases hres : μ * γbar = 1
    · have e := ht.2.2.2.2.2.2.2.2 hres
      have : κ₂ * ‖t‖ ≤ |κ₂| * R₀ :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_of_nonneg (norm_nonneg t)]
          exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
      have : 0 ≤ C₆ * R₀ ^ (1 + (β : ℝ)) := by positivity
      linarith
    · have e := ht.2.2.2.2.2.2.2.1 hres
      have : C₆ * ‖t‖ ^ (1 + (β : ℝ)) ≤ C₆ * R₀ ^ (1 + (β : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg t) (by linarith)
          (by have := β.coe_nonneg; linarith)) hC₆
      have : 0 ≤ |κ₂| * R₀ := by positivity
      linarith
  -- the reduced function is the fibre average of `V ∘ X`
  have hXeq : ∀ (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ),
      section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))) =
        a + Q.symm (WithLp.toLp 2
          (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε))) := by
    intro t z
    rw [← section4FlatteningMap_eq_anchorX]
    simp [section4FlatteningMap, section4FlatteningDelta, mul_div_assoc]
  -- bounds for `vbar`
  have hbarK : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀)),
      ‖t‖ < R₀ / 2 → |vbar.val.fst t| ≤ K := by
    filter_upwards [hpt, hFib] with t ht hf htR
    rw [ht.2.2.2.1]
    exact section8_fibre_avg_le hε _ ((hf htR).mono fun z hz => hz.2.1)
  have hvbV : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀)),
      ‖t‖ < R₀ / 2 → vbar.val.fst t = (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε)))) := by
    filter_upwards [hpt, hFib] with t ht hf htR
    rw [ht.2.2.2.1]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hf htR] with z hz
    exact hz.1.trans (congrArg V (hXeq t z))
  have hcoef : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀)),
      |(Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹| ≤ 2 * K / γ₀ ^ 2 * ‖t‖ := by
    filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin (n - 1))))
      (ε := R₀))] with t ht
    exact section8_extra_coeff hγ₀ hbond t ht
  have hexae : AEStronglyMeasurable
      (fun t => ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * vbar.val.fst t)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀)) :=
    (section8_extra_coeff_aesm hγ₀ hbond).mul (Lp.aestronglyMeasurable _)
  -- weighted norm of the extra forcing
  have hwEx := section8_stepws_extra_weight R₀ ε μ σ' s (2 * K / γ₀ ^ 2 * K)
    (2 * K / γ₀ ^ 2 * (Co * K)) hR₀ hε hμ (by linarith) hs0 hs1 hA₁ hA₂
    (fun t => ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * vbar.val.fst t) hexae
    (fun _ => by
      filter_upwards [hcoef, hbarK] with t h1 h2 htR
      rw [abs_mul]
      calc _ ≤ (2 * K / γ₀ ^ 2 * ‖t‖) * K := mul_le_mul h1 (h2 htR) (abs_nonneg _) (by positivity)
        _ = 2 * K / γ₀ ^ 2 * K * ‖t‖ := by ring)
    (fun hlt => by
      have hs : s < 1 / 2 := by linarith
      filter_upwards [hcoef, hbarK, hvbV,
        ae_restrict_mem (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin (n - 1))))
          (ε := R₀))] with t h1 h2 h3 ht htR
      have hbo := hCo hs ε hε hεR h hgeom hnorm a Q W hW V hVC hVbd hgrad j hhj hVodd t
        (by rw [mem_ball_zero_iff]; exact htR)
      rw [abs_mul, h3 htR]
      calc _ ≤ (2 * K / γ₀ ^ 2 * ‖t‖) * (Co * K * ‖t‖ * (ε + ‖t‖ ^ 2) ^ (-s)) :=
            mul_le_mul h1 hbo (abs_nonneg _) (by positivity)
        _ = 2 * K / γ₀ ^ 2 * (Co * K) * ‖t‖ ^ 2 * (ε + ‖t‖ ^ 2) ^ (-s) := by ring)
  have hexmem : MemLp (fun t => μ⁻¹ * (((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) *
      vbar.val.fst t)) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2))) := by
    refine MemLp.of_bound ((hexae.const_mul μ⁻¹).mono_measure hmono)
      (μ⁻¹ * (2 * K / γ₀ ^ 2 * K * R₀)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hcoef,
      ae_restrict_of_ae_restrict_of_subset hsub hbarK, hball] with t h1 h2 htR
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hμ), abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hμ).le
    calc _ ≤ (2 * K / γ₀ ^ 2 * ‖t‖) * K := mul_le_mul h1 (h2 htR) (abs_nonneg _) (by positivity)
      _ ≤ 2 * K / γ₀ ^ 2 * R₀ * K := by gcongr; linarith
      _ = 2 * K / γ₀ ^ 2 * K * R₀ := by ring
  -- the μ-divided reduced equation on the half ball
  have hred1 := (section5_reduced_mu_division (n - 1) _ ε μ γbar hε hμ hγ (div_pos hε hμ)
    (mul_pos hμ hγ) vbar F₀ (fun t => G₁ t + G₂ t +
      ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * vbar.val.fst t)).1 hred
  have hred2 := section5_reduced_solution_restrict_ball (n - 1) R₀ (R₀ / 2) (ε / μ) (μ * γbar)
    (by linarith) (div_pos hε hμ) (mul_pos hμ hγ) vbar _ _ hred1
  obtain ⟨vb, hvb, hvbred⟩ := hred2
  have hvbf := section5_rd_w_formula R₀ ε (fun t => vbar.val.fst t) (fun t => vb.val.fst t)
    (fun t z => w.val.fst (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))))) V
    (fun t z => a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε))))
    hvb (hpt2.mono fun t ht => ht.2.2.2.1)
    ((ae_restrict_of_ae_restrict_of_subset hsub hFib).mono fun t ht htR =>
      (ht htR).mono fun z hz => hz.1.trans (congrArg V (hXeq t z)))
  -- weighted norms of `G`
  have hsubd : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2) \ {0}) ≤
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀) :=
    Measure.restrict_mono (Set.sdiff_subset.trans hsub) le_rfl
  have hwG2 := section8_stepws_G2_weight (μγ := μ * γbar) (β := β) (κ := κ₂) hR2 hε hμ hC₆ hκ0 hs0
    hs1 hres1 hres2 G₂ (hG2m0.mono_measure hsubd)
    (fun hne => hpt2.mono fun t ht => ht.2.2.2.2.2.2.2.1 hne)
    (fun heq => hpt2.mono fun t ht => ht.2.2.2.2.2.2.2.2 heq)
  have hwG2' : section5WeightedNorm (ε / μ) (div_pos hε hμ) (σ' - 1) s (Metric.ball 0 (R₀ / 2))
      (fun t => μ⁻¹ * G₂ t) ≤ ENNReal.ofReal (μ⁻¹ * C₆ * (R₀ / 2) ^ ((β : ℝ) - σ' + 2 * s) +
      μ⁻¹ * K * (R₀ / 2) ^ (0 - σ' + 2 * s)) := by
    refine hwG2.trans (ENNReal.ofReal_le_ofReal ?_)
    have : μ⁻¹ * κ₂ * (R₀ / 2) ^ (0 - σ' + 2 * s) ≤ μ⁻¹ * K * (R₀ / 2) ^ (0 - σ' + 2 * s) := by
      gcongr
    linarith
  have hG1ae' := hG1ae.mono_measure hsubd
  have hG2ae' := (hG2m0.const_mul μ⁻¹).mono_measure hsubd
  have hexae' := (hexae.const_mul μ⁻¹).mono_measure hsubd
  have hwG : section5WeightedNorm (ε / μ) (div_pos hε hμ) (σ' - 1) s (Metric.ball 0 (R₀ / 2))
      (fun t => μ⁻¹ * (G₁ t + G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) *
        vbar.val.fst t)) ≤ ENNReal.ofReal (C * C₆ * (K + 1) + (μ⁻¹ * C₆ * (R₀ / 2) ^ ((β : ℝ) - σ' + 2 * s) +
      μ⁻¹ * K * (R₀ / 2) ^ (0 - σ' + 2 * s)) +
      (μ⁻¹ * (2 * K / γ₀ ^ 2 * K) * (R₀ / 2) ^ (0 - σ' + 2 * s) +
      μ⁻¹ * (2 * K / γ₀ ^ 2 * (Co * K)) * (min μ 1) ^ (-s) * R₀ ^ (1 - σ'))) := by
    have e : (fun t => μ⁻¹ * (G₁ t + G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) *
        vbar.val.fst t)) = fun t => (μ⁻¹ * G₁ t + μ⁻¹ * G₂ t) + μ⁻¹ * (((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ +
        (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * vbar.val.fst t) := by
      funext t; ring
    rw [e]
    refine (section5_weighted_add_scalar (n - 1) (ε / μ) (div_pos hε hμ) (σ' - 1) s _ _ _
      ((hG1ae').add hG2ae') hexae').trans ?_
    refine (add_le_add ((section5_weighted_add_scalar (n - 1) (ε / μ) (div_pos hε hμ) (σ' - 1) s _ _ _
      hG1ae' hG2ae').trans (add_le_add hwG1 hwG2')) hwEx).trans ?_
    rw [← ENNReal.ofReal_add hXf hBg, ← ENNReal.ofReal_add (by positivity) hBe]
  refine ⟨hγ, vb, fun t => μ⁻¹ • F₀ t, fun t => μ⁻¹ * (G₁ t + G₂ t +
    ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * vbar.val.fst t),
    hvbf.mono (fun t ht => by simpa using ht), hvbred, hFmem, ?_,
    hwF.trans (ENNReal.ofReal_le_ofReal (by linarith)), hwG⟩
  have e2 : (fun t => μ⁻¹ * (G₁ t + G₂ t + ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) *
      vbar.val.fst t)) = (fun t => μ⁻¹ * G₁ t) + (fun t => μ⁻¹ * G₂ t) + (fun t => μ⁻¹ * (((Γ 0 t)⁻¹ -
      (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * vbar.val.fst t)) := by
    funext t; simp only [Pi.add_apply]; ring
  rw [e2]
  exact (hG1mem.add hG2mem).add hexmem

end PaperFormalization.Internal

end
