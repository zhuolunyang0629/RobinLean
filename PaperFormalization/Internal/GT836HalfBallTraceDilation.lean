module

public import PaperFormalization.Internal.GT836TraceChartStatement
public import PaperFormalization.Internal.GT836TraceChartMeasure
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Half-ball trace: the affine contraction toward `-e_j` and its `L²` continuity

`dil e t x = (1 - t) x - t e` contracts the closed half ball into the open ball and pushes a
neighbourhood of the flat part below it. Its pushforward of volume is at most `2^n` times volume for
`t ≤ 1/2`, and `F ∘ dil e t → F` in `L²` as `t → 0+` (density of continuous compactly supported functions). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836TraceChart

/-- The affine contraction `x ↦ (1 - t) x - t e` toward `-e`. -/
noncomputable def dil {n : ℕ} (e : E n) (t : ℝ) (x : E n) : E n := (1 - t) • x - t • e

theorem continuous_dil {n : ℕ} (e : E n) (t : ℝ) : Continuous (dil e t) := by
  unfold dil
  fun_prop

theorem contDiff_dil {n : ℕ} (e : E n) (t : ℝ) : ContDiff ℝ 1 (dil e t) := by
  unfold dil
  fun_prop

theorem map_dil_le {n : ℕ} (e : E n) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    Measure.map (dil e t) volume ≤ (((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) • (volume : Measure (E n)) := by
  have h1t : 0 < 1 - t := by linarith
  have hinv : ∀ x ∈ (Set.univ : Set (E n)), (1 - t)⁻¹ • (dil e t x + t • e) = x := by
    intro x _
    simp only [dil, sub_add_cancel, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul]
  have hLip : LipschitzOnWith 2 (fun y : E n => (1 - t)⁻¹ • (y + t • e)) (dil e t '' Set.univ) := by
    refine (LipschitzWith.of_dist_le_mul fun y y' => ?_).lipschitzOnWith
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, add_sub_add_right_eq_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1t)]
    have : (1 - t)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ h1t two_pos]; linarith
    push_cast
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have h := map_restrict_le n MeasurableSet.univ (Φ := dil e t) (R := Set.univ)
    (continuous_dil e t).aemeasurable (fun x _ => Set.mem_univ _) hinv hLip
  simpa only [Measure.restrict_univ, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using h

/-- `L²` distance of two representatives. -/
theorem dist_toLp_eq {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G] {μ : Measure α}
    {f g : α → G} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) = (eLpNorm (f - g) 2 μ).toReal := by
  rw [Lp.dist_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae (hf.coeFn_toLp.sub hg.coeFn_toLp))

/-- Uniform part of the dilation continuity: continuous compactly supported functions. -/
theorem tendsto_dil_sub_of_continuous {n : ℕ} {G : Type*} [NormedAddCommGroup G]
    (e : E n) {g : E n → G} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun t : ℝ => (eLpNorm (fun x => g (dil e t x) - g x) 2 volume).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  set R' : ℝ := 2 * (|R| + ‖e‖) with hR'
  set V : ℝ := (volume (Metric.closedBall (0 : E n) R')).toReal with hV
  have hVfin : volume (Metric.closedBall (0 : E n) R') < ⊤ := measure_closedBall_lt_top
  have huc := hgc.uniformContinuous_of_continuous hg
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set η : ℝ := ε / (2 * (Real.sqrt V + 1)) with hη
  have hηpos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.mp huc η hηpos
  refine ⟨min (1 / 2) (δ / (R' + ‖e‖ + 1)), lt_min (by norm_num) (div_pos hδ (by positivity)), ?_⟩
  intro t ht htd
  have ht0 : 0 < t := ht
  have htd' : t < min (1 / 2) (δ / (R' + ‖e‖ + 1)) := by
    simpa [Real.dist_eq, abs_of_pos ht0] using htd
  have ht2 : t < 1 / 2 := htd'.trans_le (min_le_left _ _)
  have htδ : t * (R' + ‖e‖ + 1) < δ := by
    have := htd'.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity)] at this
  -- support
  have hsupp : (fun x => g (dil e t x) - g x).support ⊆ Metric.closedBall (0 : E n) R' := by
    intro x hx
    by_contra hxb
    have hxR : R' < ‖x‖ := by simpa using hxb
    have hg1 : g x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hxs
      have := hR hxs
      rw [Metric.mem_closedBall, dist_zero_right] at this
      have : ‖x‖ ≤ R' := by rw [hR']; nlinarith [le_abs_self R, abs_nonneg R, norm_nonneg e]
      linarith
    have hg2 : g (dil e t x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hxs
      have h := hR hxs
      rw [Metric.mem_closedBall, dist_zero_right] at h
      have hlow : (1 - t) * ‖x‖ - t * ‖e‖ ≤ ‖dil e t x‖ := by
        have := norm_sub_norm_le ((1 - t) • x) (t • e)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < 1 - t),
          abs_of_pos ht0] at this
        simpa [dil] using this
      have : (1 / 2) * ‖x‖ ≤ (1 - t) * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have : t * ‖e‖ ≤ ‖e‖ := by nlinarith [norm_nonneg e]
      nlinarith [le_abs_self R, abs_nonneg R, norm_nonneg e]
    exact (Function.mem_support.mp hx) (by rw [hg1, hg2, sub_self])
  have hmeas : AEStronglyMeasurable (fun x => g (dil e t x) - g x) volume :=
    ((hg.comp (continuous_dil e t)).sub hg).aestronglyMeasurable
  rw [← eLpNorm_restrict_eq_of_support_subset hmeas hsupp]
  have hbound : ∀ᵐ x ∂(volume.restrict (Metric.closedBall (0 : E n) R')),
      ‖g (dil e t x) - g x‖ ≤ η := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    rw [← dist_eq_norm]
    apply (hδg _).le
    rw [dist_eq_norm]
    have hx' : ‖x‖ ≤ R' := by simpa using hx
    have : dil e t x - x = -(t • (x + e)) := by
      simp only [dil, sub_smul, one_smul, smul_add]; abel
    rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    calc t * ‖x + e‖ ≤ t * (R' + ‖e‖ + 1) := by
          apply mul_le_mul_of_nonneg_left _ ht0.le
          linarith [norm_add_le x e]
      _ < δ := htδ
  have hle := eLpNorm_le_of_ae_bound hmeas.restrict hbound (p := 2)
  rw [Measure.restrict_apply_univ] at hle
  have hfin : (volume (Metric.closedBall (0 : E n) R')) ^ ((2 : ℝ≥0∞).toReal⁻¹) *
      ENNReal.ofReal η ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      hVfin.ne) ENNReal.ofReal_ne_top
  have h2 := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hηpos.le] at h2
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have hsq : V ^ ((2 : ℝ≥0∞).toReal⁻¹) = Real.sqrt V := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [← hV, hsq] at h2
  have hV1 : 0 < Real.sqrt V + 1 := by positivity
  calc _ ≤ Real.sqrt V * η := h2
    _ < (Real.sqrt V + 1) * η := by linarith
    _ = ε / 2 := by
        rw [hη, show (Real.sqrt V + 1) * (ε / (2 * (Real.sqrt V + 1))) =
          (Real.sqrt V + 1) * ε / ((Real.sqrt V + 1) * 2) by ring,
          mul_div_mul_left ε 2 hV1.ne']
    _ < ε := half_lt_self hε

/-- Triangle inequality behind the `L²` continuity of the contraction. -/
theorem dil_triangle {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E n) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) {F g : E n → G}
    (hF : MemLp F 2 volume) (hg : MemLp g 2 volume) :
    (eLpNorm (fun x => F (dil e t x) - F x) 2 volume).toReal ≤
      ((((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal *
          (eLpNorm (F - g) 2 volume).toReal +
        (eLpNorm (fun x => g (dil e t x) - g x) 2 volume).toReal +
        (eLpNorm (F - g) 2 volume).toReal := by
  have hmap := map_dil_le e ht0 ht
  have hdm : AEMeasurable (dil e t) volume := (continuous_dil e t).aemeasurable
  have hA : MemLp (fun x => F (dil e t x)) 2 volume := memLp_two_comp_of_map_le hdm hmap hF
  have hC : MemLp (fun x => g (dil e t x)) 2 volume := memLp_two_comp_of_map_le hdm hmap hg
  have h1 : dist (hA.toLp _) (hF.toLp _) ≤ dist (hA.toLp _) (hC.toLp _) +
      dist (hC.toLp _) (hg.toLp _) + dist (hg.toLp _) (hF.toLp _) := dist_triangle4 _ _ _ _
  have e1 : dist (hA.toLp _) (hF.toLp _) =
      (eLpNorm (fun x => F (dil e t x) - F x) 2 volume).toReal := dist_toLp_eq hA hF
  have e2 : dist (hA.toLp _) (hC.toLp _) =
      (eLpNorm (fun x => F (dil e t x) - g (dil e t x)) 2 volume).toReal := dist_toLp_eq hA hC
  have e3 : dist (hC.toLp _) (hg.toLp _) =
      (eLpNorm (fun x => g (dil e t x) - g x) 2 volume).toReal := dist_toLp_eq hC hg
  have e4 : dist (hg.toLp _) (hF.toLp _) = (eLpNorm (F - g) 2 volume).toReal := by
    rw [dist_comm]
    exact dist_toLp_eq hF hg
  have b2 : (eLpNorm (fun x => F (dil e t x) - g (dil e t x)) 2 volume).toReal ≤
      ((((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal *
        (eLpNorm (F - g) 2 volume).toReal :=
    lpNorm_two_comp_le_of_map_le hdm hmap (hF.sub hg)
  rw [e1, e2, e3, e4] at h1
  linarith

/-- Continuity of the affine contraction in `L²`. -/
theorem tendsto_dil_sub {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E n) {F : E n → G} (hF : MemLp F 2 volume) :
    Tendsto (fun t : ℝ => (eLpNorm (fun x => F (dil e t x) - F x) 2 volume).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  set c : ℝ := ((((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hc1 : 0 < c + 1 := by linarith
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε' : ENNReal.ofReal (ε / (4 * (c + 1))) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  obtain ⟨g, hgc, hFg, hg, hgm⟩ := hF.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hε'
  have hFg' : (eLpNorm (F - g) 2 volume).toReal ≤ ε / (4 * (c + 1)) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFg
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  obtain ⟨δ, hδ, hδg⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_dil_sub_of_continuous e hg hgc)
    (ε / 2) (half_pos hε)
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), ?_⟩
  intro t ht htd
  have ht0 : 0 < t := ht
  have htd' : t < min δ (1 / 2) := by simpa [Real.dist_eq, abs_of_pos ht0] using htd
  have hgt := hδg ht (lt_of_lt_of_le htd (min_le_left _ _))
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] at hgt
  have htri := dil_triangle e ht0.le (htd'.trans_le (min_le_right _ _)).le hF hgm
  rw [← hc] at htri
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have hkey : c * (ε / (4 * (c + 1))) + ε / (4 * (c + 1)) = ε / 4 := by
    rw [show c * (ε / (4 * (c + 1))) + ε / (4 * (c + 1)) = (c + 1) * ε / ((c + 1) * 4) by ring,
      mul_div_mul_left ε 4 hc1.ne']
  have hprod := mul_le_mul_of_nonneg_left hFg' hc0
  linarith

end PaperFormalization.Internal.GT836TraceChart

end
