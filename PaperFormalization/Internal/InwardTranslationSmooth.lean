module

public import PaperFormalization.Internal.SegmentEstimate
public import PaperFormalization.Frozen.H1Subspace
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Smooth local inward translation with constant one. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ContDiff

namespace PaperFormalization.Internal

private lemma inwardTranslation_lpNorm_eq_sqrt_integral
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ = Real.sqrt (∫ z, ‖f z‖ ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  rw [Real.sqrt_eq_rpow]
  have htoReal : ENNReal.toReal (2 : ENNReal) = (2 : ℝ) := by simp
  rw [htoReal]
  norm_num
theorem inward_translation_smooth_local_estimate
    {d : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ := volume.restrict (W : Set E)
    let H := Sobolev.h1_subspace W
    ∀ (χ f : E → ℝ) (x : E) (r : ℝ) (a : E),
    ContDiff ℝ ∞ χ → ContDiff ℝ 1 f →
    tsupport χ ⊆ Metric.ball x (r / 2) → ‖a‖ < r / 2 →
    (∀ z ∈ closure (W : Set E) ∩ Metric.ball x r,
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, z + t • a ∈ (W : Set E)) →
    (eLpNorm (fun z ↦ (W : Set E).indicator
      (fun y ↦ χ y * f y) (z + a) - χ z * f z) 2 μ).toReal ≤
    ‖a‖ * (eLpNorm (fun z ↦ χ z • gradient f z +
      f z • gradient χ z) 2 μ).toReal := by
  intro E μ _H χ f x r a hχ hf hsχ ha hshift
  let A : Set E := (W : Set E) ∩ Metric.ball x r
  let p : E → ℝ := fun z ↦ χ z * f z
  let q : E → E := fun z ↦ χ z • gradient f z + f z • gradient χ z
  let v : E → ℝ := fun z ↦ p (z + a) - p z
  let D : E → ℝ := fun z ↦ (W : Set E).indicator p (z + a) - χ z * f z
  have hr : 0 < r := by linarith [norm_nonneg a]
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hp1 : ContDiff ℝ 1 p := by
    simpa only [p] using hχ1.mul hf
  have hcχ : HasCompactSupport χ :=
    (isCompact_closedBall x (r / 2)).of_isClosed_subset (isClosed_tsupport χ)
      (hsχ.trans Metric.ball_subset_closedBall)
  have hpc : HasCompactSupport p := by
    change HasCompactSupport (χ * f)
    exact hcχ.mul_right
  have hgradp_cont : Continuous (gradient p) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hp1.continuous_fderiv one_ne_zero)
  have hgradp_compact : HasCompactSupport (gradient p) := by
    change HasCompactSupport ((InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ p)
    exact (hpc.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ E).symm)
  have hprod (z : E) : gradient p z = q z := by
    apply (InnerProductSpace.toDual ℝ E).injective
    simp only [toDual_gradient]
    dsimp [q]
    rw [map_add, map_smul, map_smul, toDual_gradient, toDual_gradient,
      fderiv_fun_mul (hχ1.differentiable_one z) (hf.differentiable_one z)]
  have hq_cont : Continuous q := by
    rw [show q = gradient p from funext fun z ↦ (hprod z).symm]
    exact hgradp_cont
  have hq_compact : HasCompactSupport q := by
    rw [show q = gradient p from funext fun z ↦ (hprod z).symm]
    exact hgradp_compact
  have hp_mem : MemLp p 2 volume := hp1.continuous.memLp_of_hasCompactSupport hpc
  have hq_mem : MemLp q 2 volume := hq_cont.memLp_of_hasCompactSupport hq_compact
  have hpW : MemLp p 2 μ := hp_mem.restrict _
  have hqW : MemLp q 2 μ := hq_mem.restrict _
  have hv_mem : MemLp v 2 volume := by
    have hT : MeasurePreserving (fun z : E ↦ z + a) volume volume :=
      measurePreserving_add_right volume a
    exact (hp_mem.comp_measurePreserving hT).sub hp_mem
  have hAmeas : MeasurableSet A := by
    exact W.isOpen.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hseg : ∀ z ∈ A, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      z + t • a ∈ (W : Set E) := by
    intro z hz t ht
    by_cases ht0 : t = 0
    · simpa [ht0] using hz.1
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      exact hshift z ⟨subset_closure hz.1, hz.2⟩ t ⟨htpos, ht.2⟩
  have hprodAE : gradient p =ᵐ[μ] q := Filter.Eventually.of_forall hprod
  have hgradpW : MemLp (gradient p) 2 μ := (memLp_congr_ae hprodAE).mpr hqW
  have hR := smooth_translate_sub_l2_le W A hAmeas a p hp1 hpW hgradpW hseg
  have hR' : (∫ z in A, |v z| ^ 2 ∂volume) ≤
      ‖a‖ ^ 2 * ∫ z in (W : Set E), ‖q z‖ ^ 2 ∂volume := by
    simpa only [v, p, q, hprod, Real.norm_eq_abs] using hR
  have hDae : D =ᵐ[μ] A.indicator v := by
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with z hzW
    by_cases hzball : z ∈ Metric.ball x r
    · have hzclos : z ∈ closure (W : Set E) := subset_closure hzW
      have hzaW := hshift z ⟨hzclos, hzball⟩ 1 ⟨by norm_num, le_rfl⟩
      have hzaW' : z + a ∈ (W : Set E) := by simpa only [one_smul] using hzaW
      simp [D, A, v, p, hzW, hzball, hzaW']
    · have hχz : χ z = 0 := image_eq_zero_of_notMem_tsupport (by
        intro hzχ
        have hrhalf : r / 2 ≤ r := by linarith [norm_nonneg a]
        have hzχball : z ∈ Metric.ball x (r / 2) := hsχ hzχ
        have hzχball' : z ∈ Metric.ball x r := Metric.ball_subset_ball hrhalf hzχball
        exact hzball hzχball')
      have hχza : χ (z + a) = 0 := image_eq_zero_of_notMem_tsupport (by
        intro hzχ
        have hd : dist (z + a) x < r / 2 := hsχ hzχ
        have hdz : dist z x < r := by
          calc
            dist z x ≤ dist z (z + a) + dist (z + a) x := dist_triangle _ _ _
            _ = ‖a‖ + dist (z + a) x := by rw [dist_self_add_right]
            _ < r / 2 + r / 2 := add_lt_add ha hd
            _ = r := add_halves r
        exact hzball hdz)
      have hzA : z ∉ A := by simp [A, hzW, hzball]
      have hDzero : D z = 0 := by
        dsimp [D]
        by_cases hzaW : z + a ∈ (W : Set E)
        · rw [Set.indicator_of_mem hzaW]
          simp [p, hχza, hχz]
        · simp [Set.indicator_of_notMem hzaW, hχz]
      simp [hzA, hDzero]
  have hnormD : eLpNorm D 2 μ = eLpNorm v 2 (volume.restrict A) := by
    rw [eLpNorm_congr_ae hDae]
    have hsub : A ⊆ (W : Set E) := fun _ hz ↦ hz.1
    have hsplit : A.indicator v = (W : Set E).indicator (A.indicator v) := by
      funext z
      by_cases hzW : z ∈ (W : Set E)
      · simp [hzW]
      · have hzA : z ∉ A := fun hz ↦ hzW (hsub hz)
        simp [hzW, hzA]
    have hWnorm : eLpNorm (A.indicator v) 2 μ =
        eLpNorm (A.indicator v) 2 volume := by
      calc
        eLpNorm (A.indicator v) 2 μ =
            eLpNorm ((W : Set E).indicator (A.indicator v)) 2 volume := by
          dsimp [μ]
          exact (eLpNorm_indicator_eq_eLpNorm_restrict
            W.isOpen.measurableSet.nullMeasurableSet).symm
        _ = eLpNorm (A.indicator v) 2 volume :=
          congrArg (fun g : E → ℝ => eLpNorm g 2 volume) hsplit.symm
    rw [hWnorm, eLpNorm_indicator_eq_eLpNorm_restrict hAmeas.nullMeasurableSet]
  have hleftnorm := inwardTranslation_lpNorm_eq_sqrt_integral (f := v)
    (hv_mem.restrict A)
  have hrightnorm := inwardTranslation_lpNorm_eq_sqrt_integral (f := q) hqW
  have hR'' : lpNorm v 2 (volume.restrict A) ≤ ‖a‖ * lpNorm q 2 μ := by
    rw [hleftnorm, hrightnorm]
    have hRmeasure : (∫ z in A, |v z| ^ 2 ∂volume) ≤
        ‖a‖ ^ 2 * ∫ z in (W : Set E), ‖q z‖ ^ 2 ∂volume := hR'
    have hsqrt := Real.sqrt_le_sqrt hRmeasure
    have hqint : (∫ z in (W : Set E), ‖q z‖ ^ 2 ∂volume) =
        ∫ z, ‖q z‖ ^ 2 ∂μ := rfl
    calc
      Real.sqrt (∫ z in A, ‖v z‖ ^ 2 ∂volume) ≤
          Real.sqrt (‖a‖ ^ 2 * ∫ z in (W : Set E), ‖q z‖ ^ 2 ∂volume) := by
            simpa only [Real.norm_eq_abs] using hsqrt
      _ = ‖a‖ * Real.sqrt (∫ z in (W : Set E), ‖q z‖ ^ 2 ∂volume) := by
            rw [Real.sqrt_mul (sq_nonneg ‖a‖) _, Real.sqrt_sq (norm_nonneg _)]
      _ = ‖a‖ * Real.sqrt (∫ z, ‖q z‖ ^ 2 ∂μ) := by rw [hqint]
  rw [hnormD, toReal_eLpNorm, toReal_eLpNorm]
  exact hR''

end PaperFormalization.Internal

end
