module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import PaperFormalization.Internal.H1SmoothSequence
public import PaperFormalization.Internal.WeakGradientBasic
public import PaperFormalization.Internal.SegmentEstimate

/-!
# Whole-space L² translation control for weak gradients.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped ContDiff NNReal ENNReal Topology

namespace PaperFormalization.Internal

theorem uniform_smoothing_eLpNorm_eq_sqrt_integral_sq
    {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (w : EuclideanSpace ℝ (Fin d) → F) (hw : MemLp w 2 volume) :
    (eLpNorm w 2 volume).toReal =
      Real.sqrt (∫ x, ‖w x‖ ^ 2 ∂volume) := by
  rw [MeasureTheory.toReal_eLpNorm,
    MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num) hw.aestronglyMeasurable]
  norm_num [Real.sqrt_eq_rpow, Real.rpow_two]

theorem uniform_smoothing_smooth_translate_l2_le
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ 1 f) (hflp : MemLp f 2 volume)
    (hgradlp : MemLp (gradient f) 2 volume)
    (a : EuclideanSpace ℝ (Fin d)) :
    (eLpNorm (fun x ↦ f (x + a) - f x) 2 volume).toReal ≤
      ‖a‖ * (eLpNorm (gradient f) 2 volume).toReal := by
  have hdiff : MemLp (fun x ↦ f (x + a) - f x) 2 volume :=
    (hflp.comp_measurePreserving (measurePreserving_add_right volume a)).sub hflp
  have hgradlp' : MemLp (gradient f) 2
      (volume.restrict ((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d)))) := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hgradlp
  have hflp' : MemLp f 2
      (volume.restrict ((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d)))) := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hflp
  have hR := smooth_translate_sub_l2_le
    (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) Set.univ MeasurableSet.univ
    a f hf hflp' hgradlp' (fun _ _ _ _ ↦ Set.mem_univ _)
  have hformula_diff := uniform_smoothing_eLpNorm_eq_sqrt_integral_sq
    (fun x ↦ f (x + a) - f x) hdiff
  have hformula_grad := uniform_smoothing_eLpNorm_eq_sqrt_integral_sq
    (gradient f) hgradlp
  have hInt : (∫ x, |f (x + a) - f x| ^ 2 ∂volume) ≤
      ‖a‖ ^ 2 * ∫ x, ‖gradient f x‖ ^ 2 ∂volume := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hR
  have hInt' : (∫ x, ‖f (x + a) - f x‖ ^ 2 ∂volume) ≤
      ‖a‖ ^ 2 * ∫ x, ‖gradient f x‖ ^ 2 ∂volume := by
    simpa only [Real.norm_eq_abs] using hInt
  rw [hformula_diff]
  calc
    Real.sqrt (∫ x, ‖f (x + a) - f x‖ ^ 2 ∂volume) ≤
        Real.sqrt (‖a‖ ^ 2 * ∫ x, ‖gradient f x‖ ^ 2 ∂volume) :=
      Real.sqrt_le_sqrt hInt'
    _ = ‖a‖ * Real.sqrt (∫ x, ‖gradient f x‖ ^ 2 ∂volume) := by
      rw [Real.sqrt_mul (sq_nonneg ‖a‖), Real.sqrt_sq_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
    _ = ‖a‖ * (eLpNorm (gradient f) 2 volume).toReal := by rw [hformula_grad]

theorem uniform_smoothing_translation_bound_aux
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfg : PaperFormalization.Sobolev.has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) f g) :
    ∀ a : EuclideanSpace ℝ (Fin d),
      (eLpNorm (fun x ↦ f (x + a) - f x) 2 volume).toReal ≤
        ‖a‖ * (eLpNorm g 2 volume).toReal := by
  let u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hf.toLp f
  let v : Lp (EuclideanSpace ℝ (Fin d)) 2 volume := hg.toLp g
  have hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] f := hf.coeFn_toLp
  have hv : (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume] g := hg.coeFn_toLp
  have hug : PaperFormalization.Sobolev.has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) u v := by
    exact (has_weak_gradient_on_congr_ae hu.restrict hv.restrict).mpr hfg
  obtain ⟨F, hF, hFscalar, hFvector⟩ :=
    exists_contDiff_sequence_tendsto_l2_pair u v hug
  intro a
  let shift : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →+ Lp ℝ 2 volume :=
    Lp.compMeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x + a)
      (measurePreserving_add_right volume a)
  have hshift_iso : Isometry shift :=
    Lp.isometry_compMeasurePreserving (measurePreserving_add_right volume a)
  have hTargetRep : (shift u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (fun x ↦ f (x + a)) := by
    change Lp.compMeasurePreserving (fun x ↦ x + a)
      (measurePreserving_add_right volume a) (hf.toLp f) =ᵐ[volume] _
    rw [Lp.toLp_compMeasurePreserving]
    exact (hf.comp_measurePreserving (measurePreserving_add_right volume a)).coeFn_toLp
  have hTarget : dist (shift u) u =
      (eLpNorm (fun x ↦ f (x + a) - f x) 2 volume).toReal := by
    rw [Lp.dist_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (hTargetRep.sub hu))
  let uₙ : ℕ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun n ↦ (hF n).2.1.toLp (F n)
  let vₙ : ℕ → Lp (EuclideanSpace ℝ (Fin d)) 2 volume :=
    fun n ↦ (hF n).2.2.1.toLp (gradient (F n))
  have hscalarDist (n : ℕ) : dist (uₙ n) u =
      (eLpNorm (fun x ↦ F n x - u x) 2 volume).toReal := by
    rw [Lp.dist_def]
    exact congrArg ENNReal.toReal
      (eLpNorm_congr_ae ((hF n).2.1.coeFn_toLp.sub Filter.EventuallyEq.rfl))
  have hvectorDist (n : ℕ) : dist (vₙ n) v =
      (eLpNorm (fun x ↦ gradient (F n) x - v x) 2 volume).toReal := by
    rw [Lp.dist_def]
    exact congrArg ENNReal.toReal
      (eLpNorm_congr_ae ((hF n).2.2.1.coeFn_toLp.sub Filter.EventuallyEq.rfl))
  have hscalarConverges : Tendsto (fun n ↦ dist (uₙ n) u) atTop (𝓝 0) := by
    simpa only [hscalarDist] using hFscalar
  have hvectorConverges : Tendsto (fun n ↦ dist (vₙ n) v) atTop (𝓝 0) := by
    simpa only [hvectorDist] using hFvector
  have hvₙconverges : Tendsto vₙ atTop (𝓝 v) :=
    tendsto_iff_dist_tendsto_zero.2 hvectorConverges
  have hnormₙconverges : Tendsto (fun n ↦ ‖vₙ n‖) atTop (𝓝 ‖v‖) :=
    continuous_norm.continuousAt.tendsto.comp hvₙconverges
  have hbound (n : ℕ) : dist (shift u) u ≤
      2 * dist (uₙ n) u + ‖a‖ * ‖vₙ n‖ := by
    calc
      dist (shift u) u ≤ dist (shift u) (shift (uₙ n)) + dist (shift (uₙ n)) u :=
        dist_triangle _ _ _
      _ = dist u (uₙ n) + dist (shift (uₙ n)) u := by
        rw [hshift_iso.dist_eq]
      _ ≤ dist u (uₙ n) +
          (dist (shift (uₙ n)) (uₙ n) + dist (uₙ n) u) := by
        exact add_le_add le_rfl (dist_triangle (shift (uₙ n)) (uₙ n) u)
      _ = 2 * dist (uₙ n) u + dist (shift (uₙ n)) (uₙ n) := by
        rw [dist_comm u (uₙ n)]
        ring
      _ ≤ 2 * dist (uₙ n) u + ‖a‖ * ‖vₙ n‖ := by
        have hSmooth := uniform_smoothing_smooth_translate_l2_le
          (F n) ((hF n).1.of_le (by simp)) (hF n).2.1 (hF n).2.2.1 a
        have hshiftrep : (shift (uₙ n) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
            (fun x ↦ F n (x + a)) := by
          change Lp.compMeasurePreserving (fun x ↦ x + a)
            (measurePreserving_add_right volume a)
              ((hF n).2.1.toLp (F n)) =ᵐ[volume] _
          rw [Lp.toLp_compMeasurePreserving]
          exact ((hF n).2.1.comp_measurePreserving
            (measurePreserving_add_right volume a)).coeFn_toLp
        have hdistSmooth : dist (shift (uₙ n)) (uₙ n) =
            (eLpNorm (fun x ↦ F n (x + a) - F n x) 2 volume).toReal := by
          rw [Lp.dist_def]
          exact congrArg ENNReal.toReal
            (eLpNorm_congr_ae (hshiftrep.sub ((hF n).2.1.coeFn_toLp)))
        have hvnorm : ‖vₙ n‖ = (eLpNorm (gradient (F n)) 2 volume).toReal := by
          rw [Lp.norm_def]
          exact congrArg ENNReal.toReal
            (eLpNorm_congr_ae (hF n).2.2.1.coeFn_toLp)
        rw [hdistSmooth, hvnorm]
        exact add_le_add le_rfl hSmooth
  have hrhs : Tendsto (fun n ↦ 2 * dist (uₙ n) u + ‖a‖ * ‖vₙ n‖)
      atTop (𝓝 (‖a‖ * ‖v‖)) := by
    have hfirst : Tendsto (fun n ↦ 2 * dist (uₙ n) u) atTop (𝓝 0) := by
      have hmul : Continuous (fun x : ℝ ↦ (2 : ℝ) * x) := by fun_prop
      have h := hmul.continuousAt.tendsto.comp hscalarConverges
      change Tendsto (fun n : ℕ ↦ (2 : ℝ) * dist (uₙ n) u) atTop (𝓝 ((2 : ℝ) * 0)) at h
      simpa only [mul_zero] using h
    have hsecond : Tendsto (fun n ↦ ‖a‖ * ‖vₙ n‖) atTop (𝓝 (‖a‖ * ‖v‖)) :=
      by
        have h := (show Continuous (fun x : ℝ ↦ ‖a‖ * x) from by fun_prop).continuousAt.tendsto.comp hnormₙconverges
        change Tendsto (fun n : ℕ ↦ ‖a‖ * ‖vₙ n‖) atTop (𝓝 (‖a‖ * ‖v‖)) at h
        exact h
    simpa only [zero_add] using hfirst.add hsecond
  have hlimit : dist (shift u) u ≤ ‖a‖ * ‖v‖ :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs hbound
  have hvnorm : ‖v‖ = (eLpNorm g 2 volume).toReal := by
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae hv)
  rw [hTarget, hvnorm] at hlimit
  exact hlimit

end PaperFormalization.Internal

end
