module

public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Internal.Section5UHGapPaths
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Section 5 (Lemma 5.5): volumes of gap patches

`section5_uh_gapSet_volume_eq`: through the chart `x ↦ Q (x - a)`, the volume of a clipped gap
patch is a fixed multiple (depending only on `Q`) of the product volume of the region between the
two shifted graphs. `section5_uh_patch_volume_le`: at the legal thin scale `r = √(ε + ‖ξ‖²)/4`
the doubled patch has volume at most `2^(n-1) · 4 (1 + 6 c₂) / min 1 c₁` times the patch. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- Gap patches have volume `c · (product volume of the region between the graphs)`. -/
theorem section5_uh_gapSet_volume_eq {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) :
    ∃ c : ℝ≥0, ∀ (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
      (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ),
      volume (section3GapSet Set.univ a Q ε R h ξ s) =
        (c : ℝ≥0∞) * volume (regionBetween (fun t => -ε / 2 + h 1 t) (fun t => ε / 2 + h 0 t)
          {t | ‖t‖ < R ∧ ‖t - ξ‖ < s}) := by
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) × ℝ :=
    Q.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ ℝ)
  have hL : ∀ x, L x = ((Q x).fst, (Q x).snd) := fun x => rfl
  have := L.isAddHaarMeasure_map (volume : Measure (EuclideanSpace ℝ (Fin n)))
  obtain ⟨c, hmap⟩ : ∃ c : ℝ≥0, Measure.map L volume =
      c • ((volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).prod (volume : Measure ℝ)) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨c, ?_⟩
  intro ε R h ξ s
  set S := regionBetween (fun t => -ε / 2 + h 1 t) (fun t => ε / 2 + h 0 t)
    {t : EuclideanSpace ℝ (Fin (n - 1)) | ‖t‖ < R ∧ ‖t - ξ‖ < s} with hS
  have hset : section3GapSet Set.univ a Q ε R h ξ s = (fun x => -a + x) ⁻¹' (L ⁻¹' S) := by
    ext x
    simp only [section3GapSet, hS, regionBetween, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_univ, true_and, hL, Set.mem_Ioo, neg_add_eq_sub]
    tauto
  have hmapS : Measure.map L volume S = volume (L ⁻¹' S) :=
    L.toHomeomorph.toMeasurableEquiv.map_apply S
  rw [hset, measure_preimage_add, ← hmapS, hmap, Measure.coe_nnreal_smul_apply,
    Measure.volume_eq_prod]

/-- The product volume of the region between the shifted graphs is the integral of the gap
height. -/
theorem section5_uh_regionBetween_volume {d : ℕ} {R c₁ c₂ : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    volume (regionBetween (fun t => -ε / 2 + h 1 t) (fun t => ε / 2 + h 0 t)
      {t : EuclideanSpace ℝ (Fin d) | ‖t‖ < R ∧ ‖t - ξ‖ < s}) =
      ∫⁻ t in {t : EuclideanSpace ℝ (Fin d) | ‖t‖ < R ∧ ‖t - ξ‖ < s},
        ENNReal.ofReal (ε + h 0 t - h 1 t) := by
  have hSo : IsOpen {t : EuclideanSpace ℝ (Fin d) | ‖t‖ < R ∧ ‖t - ξ‖ < s} :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hsub : {t : EuclideanSpace ℝ (Fin d) | ‖t‖ < R ∧ ‖t - ξ‖ < s} ⊆ Metric.ball 0 R :=
    fun t ht => mem_ball_zero_iff.mpr ht.1
  have hc : ∀ i, ContinuousOn (h i) {t : EuclideanSpace ℝ (Fin d) | ‖t‖ < R ∧ ‖t - ξ‖ < s} :=
    fun i => (hg.1 i).2.2.continuousOn.mono hsub
  have hf1 : ContinuousOn (fun t => -ε / 2 + h 1 t)
      {t : EuclideanSpace ℝ (Fin d) | ‖t‖ < R ∧ ‖t - ξ‖ < s} := continuousOn_const.add (hc 1)
  have hf0 : ContinuousOn (fun t => ε / 2 + h 0 t)
      {t : EuclideanSpace ℝ (Fin d) | ‖t‖ < R ∧ ‖t - ξ‖ < s} := continuousOn_const.add (hc 0)
  rw [Measure.volume_eq_prod, volume_regionBetween_eq_lintegral
    (hf1.aemeasurable hSo.measurableSet) (hf0.aemeasurable hSo.measurableSet) hSo.measurableSet]
  congr 1
  funext t
  congr 1
  simp only [Pi.sub_apply]
  ring

/-- Gap height upper bound near `ξ`: `ε + h₀ t - h₁ t ≤ (1 + 6 c₂)(ε + ‖ξ‖²)` when
`‖t - ξ‖ ≤ D` and `4 D² ≤ ε + ‖ξ‖²`. -/
theorem section5_uh_gap_height_le {d : ℕ} {R c₁ c₂ ε D : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (hc₂ : 0 < c₂) (hε : 0 ≤ ε) {ξ t : EuclideanSpace ℝ (Fin d)}
    (ht : t ∈ Metric.ball 0 R) (htξ : ‖t - ξ‖ ≤ D) (hD : 4 * D ^ 2 ≤ ε + ‖ξ‖ ^ 2) :
    ε + h 0 t - h 1 t ≤ (1 + 6 * c₂) * (ε + ‖ξ‖ ^ 2) := by
  obtain ⟨-, hq0'⟩ := abs_le.mp (section3_graph_value_quadratic_bound hg hc₂ (i := 0) ht)
  obtain ⟨hq1, -⟩ := abs_le.mp (section3_graph_value_quadratic_bound hg hc₂ (i := 1) ht)
  have hup := section5_uh_weight_upper htξ
  have e1 := mul_le_mul_of_nonneg_left hup hc₂.le
  have e2 := mul_le_mul_of_nonneg_left hD hc₂.le
  have e3 : 0 ≤ c₂ * ε := by positivity
  have e4 : 0 ≤ c₂ * ‖ξ‖ ^ 2 := by positivity
  linarith [sq_nonneg ‖ξ‖]

/-- Gap height lower bound: `min 1 c₁ · (ε + ‖t‖²) ≤ ε + h₀ t - h₁ t`. -/
theorem section5_uh_gap_height_ge {d : ℕ} {R c₁ c₂ ε : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (hε : 0 ≤ ε) {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Metric.ball 0 R) :
    min 1 c₁ * (ε + ‖t‖ ^ 2) ≤ ε + h 0 t - h 1 t := by
  have hc := hg.2.1 t ht
  have e2 : min 1 c₁ * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right (min_le_left 1 c₁) hε
  have e3 : min 1 c₁ * ‖t‖ ^ 2 ≤ c₁ * ‖t‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right 1 c₁) (by positivity)
  linarith

/-- Volume comparison of the doubled patch with the patch at the legal thin scale. -/
theorem section5_uh_patch_volume_le {n : ℕ} {R c₁ c₂ ε : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hε : 0 < ε) (hεR : ε ≤ R ^ 2 / 16) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    {ξ : EuclideanSpace ℝ (Fin (n - 1))} (hξ : ‖ξ‖ < R / 2) :
    volume (section3GapSet Set.univ a Q ε R h ξ (2 * section3Scale ε ξ)) ≤
      ENNReal.ofReal (2 ^ (n - 1) * (4 * (1 + 6 * c₂) / min 1 c₁)) *
        volume (section3GapSet Set.univ a Q ε R h ξ (section3Scale ε ξ)) := by
  obtain ⟨c, hvol⟩ := section5_uh_gapSet_volume_eq a Q
  rw [hvol, hvol, section5_uh_regionBetween_volume hg, section5_uh_regionBetween_volume hg]
  obtain ⟨r, hr⟩ : ∃ r, r = section3Scale ε ξ := ⟨_, rfl⟩
  rw [← hr]
  have hX := norm_nonneg ξ
  have hq0 : 0 < ε + ‖ξ‖ ^ 2 := by positivity
  have hrq : r = Real.sqrt (ε + ‖ξ‖ ^ 2) / 4 := hr
  have hr0 : 0 < r := by rw [hrq]; positivity
  have hr2 : 16 * r ^ 2 = ε + ‖ξ‖ ^ 2 := by
    rw [hrq, div_pow, Real.sq_sqrt hq0.le]; ring
  have hR : 0 < R := by linarith
  have hξ2 : ‖ξ‖ ^ 2 < (R / 2) ^ 2 := by gcongr
  have hrR : r < R / 4 := by
    have h1 : r ^ 2 < (R / 4) ^ 2 := by linarith [sq_nonneg R]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
  have hm : 0 < min 1 c₁ := lt_min one_pos hc₁
  -- upper bound on the doubled patch
  have hup : ∫⁻ t in {t : EuclideanSpace ℝ (Fin (n - 1)) | ‖t‖ < R ∧ ‖t - ξ‖ < 2 * r},
      ENNReal.ofReal (ε + h 0 t - h 1 t) ≤
      ENNReal.ofReal ((1 + 6 * c₂) * (ε + ‖ξ‖ ^ 2)) *
        (ENNReal.ofReal ((2 * r) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1)))) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)) := by
    calc _ ≤ ∫⁻ _ in {t : EuclideanSpace ℝ (Fin (n - 1)) | ‖t‖ < R ∧ ‖t - ξ‖ < 2 * r},
          ENNReal.ofReal ((1 + 6 * c₂) * (ε + ‖ξ‖ ^ 2)) := by
          refine setLIntegral_mono measurable_const fun t ht => ENNReal.ofReal_le_ofReal ?_
          have htR : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R :=
            mem_ball_zero_iff.mpr ht.1
          exact section5_uh_gap_height_le hg hc₂ hε.le htR ht.2.le (by linarith)
      _ = ENNReal.ofReal ((1 + 6 * c₂) * (ε + ‖ξ‖ ^ 2)) *
          volume {t : EuclideanSpace ℝ (Fin (n - 1)) | ‖t‖ < R ∧ ‖t - ξ‖ < 2 * r} :=
          setLIntegral_const _ _
      _ ≤ _ := by
          refine mul_le_mul_right ?_ _
          rw [← Measure.addHaar_ball_of_pos volume ξ (by positivity : (0 : ℝ) < 2 * r)]
          refine measure_mono fun t ht => ?_
          rw [Metric.mem_ball, dist_eq_norm]
          exact ht.2
  -- lower bound on the patch
  have hlow : ENNReal.ofReal (min 1 c₁ / 4 * (ε + ‖ξ‖ ^ 2)) *
        (ENNReal.ofReal (r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1)))) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)) ≤
      ∫⁻ t in {t : EuclideanSpace ℝ (Fin (n - 1)) | ‖t‖ < R ∧ ‖t - ξ‖ < r},
        ENNReal.ofReal (ε + h 0 t - h 1 t) := by
    have hS : {t : EuclideanSpace ℝ (Fin (n - 1)) | ‖t‖ < R ∧ ‖t - ξ‖ < r} =
        Metric.ball ξ r := by
      ext t
      simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]
      constructor
      · exact fun ht => ht.2
      · intro ht
        refine ⟨?_, ht⟩
        have := norm_le_norm_add_norm_sub' t ξ
        linarith
    rw [hS, ← Measure.addHaar_ball_of_pos volume ξ hr0, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_ball fun t ht => ENNReal.ofReal_le_ofReal ?_
    have htξ : ‖t - ξ‖ ≤ r := by rw [Metric.mem_ball, dist_eq_norm] at ht; exact ht.le
    have htR : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
      rw [mem_ball_zero_iff]
      have := norm_le_norm_add_norm_sub' t ξ
      linarith
    have hge := section5_uh_gap_height_ge hg hε.le htR
    have hw := section5_uh_weight_lower hε.le htξ (by linarith)
    have e1 := mul_le_mul_of_nonneg_left hw hm.le
    linarith
  -- combine
  have key : ENNReal.ofReal ((1 + 6 * c₂) * (ε + ‖ξ‖ ^ 2)) *
      ENNReal.ofReal ((2 * r) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1)))) =
      ENNReal.ofReal (2 ^ (n - 1) * (4 * (1 + 6 * c₂) / min 1 c₁)) *
        (ENNReal.ofReal (min 1 c₁ / 4 * (ε + ‖ξ‖ ^ 2)) *
          ENNReal.ofReal (r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))))) := by
    have hA : 0 ≤ (1 + 6 * c₂) * (ε + ‖ξ‖ ^ 2) := by positivity
    have hD : 0 ≤ min 1 c₁ / 4 * (ε + ‖ξ‖ ^ 2) := by positivity
    have hC : 0 ≤ 2 ^ (n - 1) * (4 * (1 + 6 * c₂) / min 1 c₁) := by positivity
    have hm0 : min 1 c₁ ≠ 0 := hm.ne'
    rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_mul hC]
    congr 1
    rw [mul_pow, finrank_euclideanSpace_fin]
    field_simp
  calc _ ≤ (c : ℝ≥0∞) * (ENNReal.ofReal ((1 + 6 * c₂) * (ε + ‖ξ‖ ^ 2)) *
        (ENNReal.ofReal ((2 * r) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1)))) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1))) :=
        mul_le_mul_right hup _
    _ = ENNReal.ofReal (2 ^ (n - 1) * (4 * (1 + 6 * c₂) / min 1 c₁)) *
        ((c : ℝ≥0∞) * (ENNReal.ofReal (min 1 c₁ / 4 * (ε + ‖ξ‖ ^ 2)) *
          (ENNReal.ofReal (r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1)))) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)))) := by
        rw [← mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal _), key]
        ring
    _ ≤ _ := mul_le_mul_right (mul_le_mul_right hlow _) _

end PaperFormalization.Internal
