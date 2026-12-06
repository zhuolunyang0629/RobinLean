module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import PaperFormalization.Internal.Section4FlatteningCore
public import PaperFormalization.Internal.Section4FlatteningTransport
public import PaperFormalization.Internal.Section4FlatteningAnchor
public import PaperFormalization.Internal.Section5QuadraticRemainder
public import PaperFormalization.Internal.Section5ReducedScaling
public import PaperFormalization.Internal.Section5ReducedDecayOfInputsRestrict
public import PaperFormalization.Internal.Section5UHReducedTransport
public import PaperFormalization.Internal.Section5UHReducedPackage
public import PaperFormalization.Internal.Section5MainStepWFibre
public import PaperFormalization.Internal.Section5MainStepWAe
public import PaperFormalization.Internal.Section5MainStatements5

/-! # Theorems 1.1 / 1.5, weighted reduction step: `main_reduced_weighted_statement`

From the Lemma 5.6 package (`l56_package`) and `|∇V| ≤ K q^{-s}` on `Ω_{R₀/2}`: restrict the reduced
equation to `ball 0 (R₀/2)` (`section5_reduced_solution_restrict_ball`), divide by μ
(`section5_reduced_mu_division`), identify the reduced function with the fibre average of `V ∘ X`
(`section5_rd_w_formula`), and bound the weighted norms of `μ⁻¹F` and `μ⁻¹G̃₁` by
`C C₆ (K + 1)` (`section5_stepw_pointwise_ae`, using the quadratic remainder estimate). The constant `C`
is chosen before γ, β, C₆, K, k, ε. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff
open PaperFormalization PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section5_main_reduced_weighted : main_reduced_weighted_statement := by
  intro n hn μ R₀ c₁ σ M hμ hR₀ hσ hσ1 hc₁ hM σ' s _hσ'0 hσ'σ hs0 hs1
  have hAqx := section5_quadratic_remainder_uniform (n - 1) R₀ μ hR₀ hμ σ hσ hσ1 M hM
  obtain ⟨Aq, hAq, hAqp⟩ := hAqx
  have hCx := section5_stepw_const_exists μ R₀ Aq (σ : ℝ) σ' s M hμ hR₀ hAq hM
  obtain ⟨C, Cδ, Λ, hC, hCδd, hΛd, hCF, hCG⟩ := hCx
  refine ⟨C, hC, ?_⟩
  intro γ hγ β C₆ K k ε hε hC₆ hK _hεR h hgeom hnorm hgap a Q W hW w V hVC hVw hVbd hgrad hpkg B'
  obtain ⟨Y, hY, DV, _hvm, hDVm, hDVw, vbar, F₀, G₁, G₂, hFm, hG1li, hG2li, hred, hpt⟩ := hpkg
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2) ⊆ Metric.ball 0 R₀ :=
    Metric.ball_subset_ball (by linarith)
  have hc₂ : (0 : ℝ) < 1 + M 0 + M 1 := by linarith [hM 0, hM 1]
  have hσ1r : (σ : ℝ) < 1 := by exact_mod_cast hσ1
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
  -- measurability and the weighted norms
  have hFae : AEStronglyMeasurable (fun t => μ⁻¹ • F₀ t)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀)) :=
    hFm.aestronglyMeasurable.const_smul μ⁻¹
  have hG1ae : AEStronglyMeasurable (fun t => μ⁻¹ * G₁ t)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀)) :=
    hG1li.aestronglyMeasurable.const_mul μ⁻¹
  have hwF := section5_stepw_weightedNorm_le R₀ (ε / μ) σ' s (C * C₆ * (K + 1)) hR₀
    (div_pos hε hμ) (fun t => μ⁻¹ • F₀ t) hFae
    (hmain.mono fun t ht htR ht0 => ((ht htR).1 ht0).1)
  have hwG := section5_stepw_weightedNorm_le R₀ (ε / μ) (σ' - 1) s (C * C₆ * (K + 1)) hR₀
    (div_pos hε hμ) (fun t => μ⁻¹ * G₁ t) hG1ae
    (hmain.mono fun t ht htR ht0 => ((ht htR).1 ht0).2)
  -- `L²` membership on the half ball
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
  have hG2mem : MemLp (fun t => μ⁻¹ * G₂ t) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2))) := by
    refine MemLp.of_bound ((hG2li.aestronglyMeasurable.const_mul μ⁻¹).mono_measure hmono)
      (μ⁻¹ * (C₆ * R₀ ^ (1 + (β : ℝ)) + |C₆ * (1 / k 0 + 1 / k 1)| * R₀)) ?_
    filter_upwards [hpt2, hball] with t ht htR
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hμ)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hμ).le
    exact section5_stepw_G2_le (μ * γ) C₆ β ‖t‖ R₀ (G₂ t) (k 0) (k 1) hC₆ β.coe_nonneg
      (norm_nonneg t) (by linarith) ht.2.2.2.2.2.2.2.1 ht.2.2.2.2.2.2.2.2
  -- the μ-divided reduced equation on the half ball
  have hred1 := (section5_reduced_mu_division (n - 1) _ ε μ γ hε hμ hγ (div_pos hε hμ)
    (mul_pos hμ hγ) vbar F₀ (fun t => G₁ t + G₂ t)).1 hred
  have hred2 := section5_reduced_solution_restrict_ball (n - 1) R₀ (R₀ / 2) (ε / μ) (μ * γ)
    (by linarith) (div_pos hε hμ) (mul_pos hμ hγ) vbar _ _ hred1
  obtain ⟨vb, hvb, hvbred⟩ := hred2
  have hGfun : (fun t => μ⁻¹ * (G₁ t + G₂ t)) = (fun t => μ⁻¹ * G₁ t + μ⁻¹ * G₂ t) :=
    funext fun t => mul_add _ _ _
  have hvbred' : section5_is_reduced_solution B' (ε / μ) 1 (μ * γ) (div_pos hε hμ) zero_lt_one
      (mul_pos hμ hγ) vb (fun t => μ⁻¹ • F₀ t) (fun t => μ⁻¹ * G₁ t + μ⁻¹ * G₂ t) := by
    rw [← hGfun]
    exact hvbred
  -- the reduced function is the fibre average of `V ∘ X`
  have hXeq : ∀ (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ),
      section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))) =
        a + Q.symm (WithLp.toLp 2
          (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε))) := by
    intro t z
    rw [← section4FlatteningMap_eq_anchorX]
    simp [section4FlatteningMap, section4FlatteningDelta, mul_div_assoc]
  have hvbf := section5_rd_w_formula R₀ ε (fun t => vbar.val.fst t) (fun t => vb.val.fst t)
    (fun t z => w.val.fst (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))))) V
    (fun t z => a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε))))
    hvb (hpt2.mono fun t ht => ht.2.2.2.1)
    ((ae_restrict_of_ae_restrict_of_subset hsub hFib).mono fun t ht htR =>
      (ht htR).mono fun z hz => hz.1.trans (congrArg V (hXeq t z)))
  refine ⟨vb, fun t => μ⁻¹ • F₀ t, fun t => μ⁻¹ * G₁ t, fun t => μ⁻¹ * G₂ t, hvbf, hvbred',
    hFmem, hG1mem, hG2mem, hwF, hwG, ?_, ?_⟩
  · intro hres
    filter_upwards [hpt2] with t ht
    have hg := ht.2.2.2.2.2.2.2.1 hres
    calc |μ⁻¹ * G₂ t| = μ⁻¹ * |G₂ t| := by rw [abs_mul, abs_of_pos (inv_pos.2 hμ)]
      _ ≤ μ⁻¹ * (C₆ * ‖t‖ ^ (1 + (β : ℝ))) := mul_le_mul_of_nonneg_left hg (inv_pos.2 hμ).le
      _ = μ⁻¹ * C₆ * ‖t‖ ^ (1 + (β : ℝ)) := by ring
  · intro hres
    filter_upwards [hpt2] with t ht
    have hg := ht.2.2.2.2.2.2.2.2 hres
    calc |μ⁻¹ * G₂ t| = μ⁻¹ * |G₂ t| := by rw [abs_mul, abs_of_pos (inv_pos.2 hμ)]
      _ ≤ μ⁻¹ * (C₆ * (1 / k 0 + 1 / k 1) * ‖t‖) := mul_le_mul_of_nonneg_left hg (inv_pos.2 hμ).le
      _ = μ⁻¹ * C₆ * (1 / k 0 + 1 / k 1) * ‖t‖ := by ring

end PaperFormalization.Internal

end
