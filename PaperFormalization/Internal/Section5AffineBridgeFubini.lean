module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Fubini on the region between two graphs

The integral over `{|t| < R, lo t < s < hi t}` is the iterated integral of the vertical sections.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal Interval

namespace PaperFormalization.Internal

section Fubini

theorem section5AffineBridge_slab_fubini {d : ℕ} {R M : ℝ}
    {lo hi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlo : ContDiffOn ℝ 1 lo (ball 0 R)) (hhi : ContDiffOn ℝ 1 hi (ball 0 R))
    (hM : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R, |lo t| ≤ M ∧ |hi t| ≤ M)
    (hlt : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R, lo t < hi t)
    {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hfc : Continuous f) :
    ∫ p in {p : EuclideanSpace ℝ (Fin d) × ℝ | ‖p.1‖ < R ∧ lo p.1 < p.2 ∧ p.2 < hi p.1}, f p =
      ∫ t in ball (0 : EuclideanSpace ℝ (Fin d)) R, ∫ s in lo t..hi t, f (t, s) := by
  classical
  set B : Set (EuclideanSpace ℝ (Fin d)) := ball 0 R with hB
  have hBo : IsOpen B := isOpen_ball
  have hBm : MeasurableSet B := measurableSet_ball
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Icc (-M) M) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  set S : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {p | ‖p.1‖ < R ∧ lo p.1 < p.2 ∧ p.2 < hi p.1} with hS
  have hSopen : IsOpen S := by
    have hlo' : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => lo p.1) (B ×ˢ univ) :=
      hlo.continuousOn.comp continuous_fst.continuousOn (fun p hp => hp.1)
    have hhi' : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => hi p.1) (B ×ˢ univ) :=
      hhi.continuousOn.comp continuous_fst.continuousOn (fun p hp => hp.1)
    have hc1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => p.2 - lo p.1) (B ×ˢ univ) :=
      continuous_snd.continuousOn.sub hlo'
    have hc2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => hi p.1 - p.2) (B ×ˢ univ) :=
      hhi'.sub continuous_snd.continuousOn
    have hT1 := hc1.isOpen_inter_preimage (hBo.prod isOpen_univ) (isOpen_Ioi (a := (0 : ℝ)))
    have hT2 := (hc2.mono inter_subset_left).isOpen_inter_preimage hT1 (isOpen_Ioi (a := (0 : ℝ)))
    convert hT2 using 1
    ext p
    simp only [hS, B, mem_setOf_eq, mem_inter_iff, mem_prod, mem_ball_zero_iff, mem_univ, and_true,
      mem_preimage, mem_Ioi, sub_pos]
    tauto
  have hSsub : S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Icc (-M) M := by
    rintro ⟨t, s⟩ ⟨h1, h2, h3⟩
    have ht : t ∈ B := by simpa [B] using h1
    have a1 := abs_le.mp (hM t ht).1
    have a2 := abs_le.mp (hM t ht).2
    exact ⟨by simpa using h1.le, by constructor <;> simp only at h2 h3 <;> linarith⟩
  have hfint : Integrable (S.indicator f) := by
    rw [integrable_indicator_iff hSopen.measurableSet]
    exact (hfc.continuousOn.integrableOn_compact hK).mono_set hSsub
  rw [← integral_indicator hSopen.measurableSet]
  have hv : (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) = volume.prod volume := rfl
  rw [hv, integral_prod _ (by rwa [← hv]), ← integral_indicator hBm]
  congr 1
  funext t
  by_cases ht : t ∈ B
  · have : (fun s => S.indicator f (t, s)) =
        (Ioo (lo t) (hi t)).indicator (fun s => f (t, s)) := by
      funext s
      have ht' : ‖t‖ < R := by simpa [B] using ht
      simp only [Set.indicator, hS, mem_setOf_eq, mem_Ioo, ht', true_and]
    rw [this, integral_indicator measurableSet_Ioo, indicator_of_mem ht,
      intervalIntegral.integral_of_le (hlt t ht).le, integral_Ioc_eq_integral_Ioo]
  · have : ∀ s, S.indicator f (t, s) = 0 := fun s =>
      indicator_of_notMem (fun h => ht (by simpa [B] using h.1)) _
    simp [this, indicator_of_notMem ht]

end Fubini

end PaperFormalization.Internal
