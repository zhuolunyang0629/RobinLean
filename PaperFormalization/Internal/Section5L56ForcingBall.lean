module

public import PaperFormalization.Internal.Section5L56Statements4
public import PaperFormalization.Internal.Section5UHReducedEquation
public import PaperFormalization.Internal.H1Representative
public import PaperFormalization.Internal.WeakGradientBasic
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.H1Membership
public import PaperFormalization.Frozen.Section5ReducedSolution
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

/-! # Lemma 5.6: the full-ball reduced package

`section5_l56_reduced_ball_package` proves `section5_l56_reduced_ball_package_statement`: the pattern of
`section5_rd_package` on the whole ball `B_R`, without the restriction to `B_{R/2}` and without the division by `μ`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The full-ball reduced package. -/
theorem section5_l56_reduced_ball_package : section5_l56_reduced_ball_package_statement := by
  intro d R ε μ γ hR hε hμ hγ B' hB' b Db F G₁ G₂ hbm hDbm hbw hFm hG₁m hG₂li htest ball
  have hB'eq : B' = (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) := TopologicalSpace.Opens.ext hB'
  rw [hB'] at hbm hDbm hFm hG₁m hG₂li htest
  rw [hB'eq] at hbw
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hmem : Sobolev.mem_h1_on ball b := ⟨hbm, Db, hDbm, hbw⟩
  have hex := mem_h1_on_iff_exists_lp_pair.1 hmem
  obtain ⟨U, Gd, hUb, hUG⟩ := hex
  have hGdDb : (Gd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)] Db :=
    ae_eq_of_has_weak_gradient_on
      ((has_weak_gradient_on_congr_ae hUb Filter.EventuallyEq.rfl).1 hUG) hbw
  have hUb' : (U : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)] b := hUb
  have hFi : Integrable F (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    hFm.integrable one_le_two
  have hG1i : Integrable G₁ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    hG₁m.integrable one_le_two
  have hbi : Integrable b (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    hbm.integrable one_le_two
  have hwsnd : Integrable (Gd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    (Lp.memLp Gd).integrable one_le_two
  have hwfst : Integrable (U : EuclideanSpace ℝ (Fin d) → ℝ)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    (Lp.memLp U).integrable one_le_two
  have hFli : LocallyIntegrableOn F (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict hFi.locallyIntegrable
  have hG1li : LocallyIntegrableOn G₁ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict hG1i.locallyIntegrable
  have hGli : LocallyIntegrableOn (fun t => G₁ t + G₂ t)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) volume := hG1li.add hG₂li
  have hbd : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)),
      |ε + μ * ‖t‖ ^ 2| ≤ ε + μ * R ^ 2 := by
    filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin d)))
      (ε := R))] with t ht
    have ht' : ‖t‖ < R := mem_ball_zero_iff.1 ht
    have h2 : ‖t‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg t) ht'.le 2
    rw [abs_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h2 hμ.le]
  have hc : Integrable (fun t => (ε + μ * ‖t‖ ^ 2) •
      (Gd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) t)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    section5_rd_integrable_smul_bdd hwsnd (fun t => ε + μ * ‖t‖ ^ 2) (by fun_prop)
      (ε + μ * R ^ 2) hbd
  let vbar : ↥(Sobolev.h1_subspace ball) := ⟨WithLp.toLp 2 (U, Gd), hUG⟩
  refine ⟨vbar, hUb', hGdDb, ?_⟩
  unfold Section5.section5_is_reduced_solution
  refine ⟨hFli, hGli, fun ψ hψ hψc hψs => ?_⟩
  have ht := htest ψ hψ hψc hψs
  obtain ⟨_hI1, hI2, hEq⟩ := ht
  have h2b : Integrable (fun t => 2 * γ⁻¹ * b t * ψ t)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    section5_rd_integrable_mul_test (hbi.const_mul _) ψ hψ.continuous hψc
  have h3 : Integrable (fun t => (G₁ t + G₂ t) * ψ t)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
    refine (hI2.sub h2b).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply]
    ring
  have hfirst : (fun t => (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) •
        (Gd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) t - F t)) =ᵐ[volume.restrict
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)]
      (fun t => (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • Db t - F t)) := by
    filter_upwards [hGdDb] with t ht
    rw [ht]
  have hsecond : (fun t => (2 * γ⁻¹ * (U : EuclideanSpace ℝ (Fin d) → ℝ) t + (G₁ t + G₂ t)) * ψ t)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)]
      (fun t => (2 * γ⁻¹ * b t + G₁ t + G₂ t) * ψ t) := by
    filter_upwards [hUb'] with t ht
    rw [ht, add_assoc]
  have key : (∫ t, (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) •
        (Gd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) t - F t)
        ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) +
      (∫ t, (2 * γ⁻¹ * (U : EuclideanSpace ℝ (Fin d) → ℝ) t + (G₁ t + G₂ t)) * ψ t
        ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) = 0 := by
    rw [integral_congr_ae hfirst, integral_congr_ae hsecond]
    exact hEq
  exact ⟨section5_rd_integrable_fderiv_apply hc ψ hψ hψc,
    section5_rd_integrable_fderiv_apply hFi ψ hψ hψc,
    section5_rd_integrable_mul_test (hwfst.const_mul _) ψ hψ.continuous hψc, h3, key⟩

end PaperFormalization.Internal

end
