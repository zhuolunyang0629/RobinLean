module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Support
public import PaperFormalization.Internal.Section5UHStatementsA3B
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import PaperFormalization.Internal.Section5UHReducedWeights
public import PaperFormalization.Internal.Section5UHReducedEquation
public import PaperFormalization.Internal.H1Restriction
public import PaperFormalization.Internal.H1Representative
public import PaperFormalization.Internal.WeakGradientBasic
public import PaperFormalization.Frozen.Section5WeightedNorm
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.H1Subspace

/-! # Section 5 reduced data bounds (Lemma 5.5): Package lemmas -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff
open PaperFormalization PaperFormalization.Section4 PaperFormalization.Sobolev

namespace PaperFormalization.Internal

theorem section5_rd_weighted_of_pointwise {d : ℕ} (R ε μ σ' Cc : ℝ) (hR : 0 < R) (hμ : 0 < μ)
    (hε : 0 < ε) (S : Set (EuclideanSpace ℝ (Fin d))) (hS : S = Metric.ball 0 R)
    (F₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G₁ G₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hFm : AEStronglyMeasurable F₀ (volume.restrict S))
    (hG1m : AEStronglyMeasurable G₁ (volume.restrict S))
    (hG2m : AEStronglyMeasurable G₂ (volume.restrict S))
    (hmain : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)),
      ‖t‖ < R / 2 → t ≠ 0 →
      ‖μ⁻¹ • F₀ t‖ / (‖t‖ ^ σ' * (ε / μ + ‖t‖ ^ 2) ^ (1 - 1 / 2 : ℝ)) ≤ Cc ∧
      ‖μ⁻¹ * (G₁ t + G₂ t)‖ / (‖t‖ ^ (σ' - 1) * (ε / μ + ‖t‖ ^ 2) ^ (1 - 1 / 2 : ℝ)) ≤ Cc) :
    Section5.section5WeightedNorm (ε / μ) (div_pos hε hμ) σ' (1 / 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2)) (fun t => μ⁻¹ • F₀ t) ≤
      ENNReal.ofReal Cc ∧
    Section5.section5WeightedNorm (ε / μ) (div_pos hε hμ) (σ' - 1) (1 / 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2)) (fun t => μ⁻¹ * (G₁ t + G₂ t)) ≤
      ENNReal.ofReal Cc := by
  subst hS
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by linarith)
  have hm : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2) \ {0}) :=
    measurableSet_ball.diff (measurableSet_singleton 0)
  have hS : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2) \ {0}) ≤
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
    Measure.restrict_mono (Set.diff_subset.trans hsub) le_rfl
  have h1 := ae_restrict_of_ae_restrict_of_subset
    (show Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2) \ {0} ⊆ Metric.ball 0 R from
      Set.diff_subset.trans hsub) hmain
  constructor
  · unfold Section5.section5WeightedNorm
    have hmeas : AEStronglyMeasurable (fun t : EuclideanSpace ℝ (Fin d) =>
        ‖μ⁻¹ • F₀ t‖ / (‖t‖ ^ σ' * (ε / μ + ‖t‖ ^ 2) ^ (1 - (1 / 2 : ℝ))))
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2) \ {0})) :=
      section5_rd_weight_aesm _
        ((hFm.const_smul μ⁻¹).norm.aemeasurable.mono_measure hS) _ _ _
    rw [eLpNorm_exponent_top hmeas]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [h1, ae_restrict_mem hm] with t ht htm
    have ht' : ‖t‖ < R / 2 := by simpa using htm.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (ht ht' htm.2).1
  · unfold Section5.section5WeightedNorm
    have hmeas : AEStronglyMeasurable (fun t : EuclideanSpace ℝ (Fin d) =>
        ‖μ⁻¹ * (G₁ t + G₂ t)‖ / (‖t‖ ^ (σ' - 1) * (ε / μ + ‖t‖ ^ 2) ^ (1 - (1 / 2 : ℝ))))
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2) \ {0})) :=
      section5_rd_weight_aesm _
        (((hG1m.add hG2m).const_mul μ⁻¹).norm.aemeasurable.mono_measure hS) _ _ _
    rw [eLpNorm_exponent_top hmeas]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [h1, ae_restrict_mem hm] with t ht htm
    have ht' : ‖t‖ < R / 2 := by simpa using htm.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (ht ht' htm.2).2

theorem section5_rd_package {d : ℕ} (R ε μ γ : ℝ) (hR : 0 < R) (hε : 0 < ε) (hμ : 0 < μ)
    (hγ : 0 < γ)
    (B' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hB' : (B' : Set (EuclideanSpace ℝ (Fin d))) = Metric.ball 0 R)
    (b : EuclideanSpace ℝ (Fin d) → ℝ)
    (Db F₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G₁ G₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hbm : MemLp b 2 (volume.restrict (B' : Set (EuclideanSpace ℝ (Fin d)))))
    (hDbm : MemLp Db 2 (volume.restrict (B' : Set (EuclideanSpace ℝ (Fin d)))))
    (hbw : Sobolev.has_weak_gradient_on B' b Db)
    (hFm : MemLp F₀ 2 (volume.restrict (B' : Set (EuclideanSpace ℝ (Fin d)))))
    (hG₁m : MemLp G₁ 2 (volume.restrict (B' : Set (EuclideanSpace ℝ (Fin d)))))
    (hG₂li : LocallyIntegrableOn G₂ (B' : Set (EuclideanSpace ℝ (Fin d))) volume)
    (htest : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (B' : Set (EuclideanSpace ℝ (Fin d))) →
      Integrable (fun t => (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • Db t - F₀ t))
        (volume.restrict (B' : Set (EuclideanSpace ℝ (Fin d)))) ∧
      Integrable (fun t => (2 * γ⁻¹ * b t + G₁ t + G₂ t) * ψ t)
        (volume.restrict (B' : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∫ t, (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • Db t - F₀ t)
          ∂volume.restrict (B' : Set (EuclideanSpace ℝ (Fin d)))) +
        (∫ t, (2 * γ⁻¹ * b t + G₁ t + G₂ t) * ψ t
          ∂volume.restrict (B' : Set (EuclideanSpace ℝ (Fin d)))) = 0) :
    ∃ w : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2),
        Metric.isOpen_ball⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))),
      ((w.val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2))] b) ∧
      Section5.section5_is_reduced_solution
        (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2), Metric.isOpen_ball⟩ :
          TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
        (ε / μ) 1 (μ * γ) (div_pos hε hμ) one_pos (mul_pos hμ hγ) w
        (fun t => μ⁻¹ • F₀ t) (fun t => μ⁻¹ * (G₁ t + G₂ t)) := by
  set B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨Metric.ball 0 (R / 2), Metric.isOpen_ball⟩ with hBdef
  have hB'eq : B' = (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) := TopologicalSpace.Opens.ext hB'
  rw [hB'] at hbm hDbm hFm hG₁m hG₂li htest
  rw [hB'eq] at hbw
  set B'' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ with hB''def
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by linarith)
  have hBset : (B : Set (EuclideanSpace ℝ (Fin d))) = Metric.ball 0 (R / 2) := rfl
  have hB'le : B ≤ B'' := by
    show (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ B''
    exact hsub
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  haveI hfB : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr (by rw [hBset]; exact measure_ball_lt_top.ne)
  have hmono : (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2))) ≤
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
    Measure.restrict_mono hsub le_rfl
  have hmono' : (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) ≤
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := hmono
  have hmem : Sobolev.mem_h1_on B b :=
    ⟨hbm.mono_measure hmono', Db, hDbm.mono_measure hmono', has_weak_gradient_on_mono hbw hB'le⟩
  obtain ⟨U, Gd, hUb, hUG⟩ := mem_h1_on_iff_exists_lp_pair.1 hmem
  let w : ↥(Sobolev.h1_subspace B) := ⟨WithLp.toLp 2 (U, Gd), hUG⟩
  have hGdDb : (Gd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict
      (B : Set (EuclideanSpace ℝ (Fin d)))] Db :=
    ae_eq_of_has_weak_gradient_on
      ((has_weak_gradient_on_congr_ae hUb Filter.EventuallyEq.rfl).1 hUG)
      (has_weak_gradient_on_mono hbw hB'le)
  have hFi : Integrable F₀ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    hFm.integrable one_le_two
  have hG1i : Integrable G₁ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    hG₁m.integrable one_le_two
  have hbi : Integrable b (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    hbm.integrable one_le_two
  have hFiB : Integrable (fun t => μ⁻¹ • F₀ t) (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hFi.smul μ⁻¹).mono_measure hmono'
  have hwsnd : Integrable (w.val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp w.val.snd).integrable one_le_two
  have hwfst : Integrable (w.val.fst : EuclideanSpace ℝ (Fin d) → ℝ)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp w.val.fst).integrable one_le_two
  refine ⟨w, hUb, ?_, ?_, ?_⟩
  · exact locallyIntegrableOn_of_locallyIntegrable_restrict hFiB.locallyIntegrable
  · have hG1B : Integrable G₁ (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) :=
      hG1i.mono_measure hmono'
    have hG1l := locallyIntegrableOn_of_locallyIntegrable_restrict hG1B.locallyIntegrable
    have hG2l : LocallyIntegrableOn G₂ (B : Set (EuclideanSpace ℝ (Fin d))) volume := by
      rw [hBset]; exact hG₂li.mono_set hsub
    exact (hG1l.add hG2l).smul μ⁻¹
  · intro ψ hψ hψc hψs
    have hψs' : tsupport ψ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := hψs.trans hsub
    obtain ⟨hI1, hI2, hEq⟩ := htest ψ hψ hψc hψs'
    have hc : Integrable (fun t => (ε / μ + 1 * ‖t‖ ^ 2) • w.val.snd t)
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) := by
      refine section5_rd_integrable_smul_bdd hwsnd (fun t => ε / μ + 1 * ‖t‖ ^ 2)
        (by fun_prop) (ε / μ + R ^ 2) ?_
      filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := R / 2))] with t ht
      have ht' : ‖t‖ < R / 2 := by
        have : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2) := ht
        simpa using this
      have : ‖t‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg t]
      rw [abs_of_nonneg (by positivity)]
      linarith
    refine ⟨section5_rd_integrable_fderiv_apply hc ψ hψ hψc,
      section5_rd_integrable_fderiv_apply hFiB ψ hψ hψc, ?_, ?_, ?_⟩
    · exact section5_rd_integrable_mul_test (hwfst.const_mul _) ψ hψ.continuous hψc
    · have h2b : Integrable (fun t => 2 * γ⁻¹ * b t * ψ t)
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
        section5_rd_integrable_mul_test (hbi.const_mul _) ψ hψ.continuous hψc
      have h3 : Integrable (fun t => (G₁ t + G₂ t) * ψ t)
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
        refine (hI2.sub h2b).congr (Filter.Eventually.of_forall fun t => ?_)
        simp only [Pi.sub_apply]; ring
      have h4 := (h3.const_mul μ⁻¹).mono_measure hmono'
      refine h4.congr (Filter.Eventually.of_forall fun t => ?_)
      simp only; ring
    · have hEq' : (∫ t, fderiv ℝ ψ t ((ε + μ * ‖t‖ ^ 2) • Db t - F₀ t)
          ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) +
        (∫ t, (2 * γ⁻¹ * b t + (G₁ t + G₂ t)) * ψ t
          ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) = 0 := by
        simpa only [add_assoc] using hEq
      exact section5_rd_equation_transfer R ε μ γ hR hμ b w.val.fst Db w.val.snd F₀
        (fun t => G₁ t + G₂ t) hUb hGdDb ψ hψs hEq'

theorem section5_rd_w_formula {n : ℕ} (R ε : ℝ)
    (b w' : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (uu : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (X : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin n))
    (hwb : w' =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2))] b)
    (hbt : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2))),
      b t = (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, uu t z)
    (hfib : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2))),
      ‖t‖ < R / 2 → ∀ᵐ z ∂(volume.restrict (Set.Ioo (-ε) ε)), uu t z = V (X t z)) :
    w' =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2))]
      (fun t => (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (X t z)) := by
  have hball : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2))),
      ‖t‖ < R / 2 := by
    filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin (n - 1)))) (ε := R / 2))] with t ht
    simpa using ht
  filter_upwards [hwb, hbt, hfib, hball] with t h1 h2 h3 h4
  rw [h1, h2]
  congr 1
  exact integral_congr_ae (h3 h4)

end PaperFormalization.Internal
