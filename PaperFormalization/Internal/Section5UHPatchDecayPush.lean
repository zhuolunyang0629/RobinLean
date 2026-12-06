module

public import PaperFormalization.Internal.Section5UHPatchVolume
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Section 5 (Lemma 5.5): gap patches in the product chart

`section5_pd_gap_push`: through the chart `x ↦ ((Q (x - a)).fst, (Q (x - a)).snd)` the volume of a
clipped gap patch is `c` times the product volume of the region between the shifted graphs, and the
integral over the patch of a function of the horizontal variable is at most `c · 2H` times its
integral over the horizontal ball when the shifted graphs stay in `[-H, H]`. Elementary facts at a
thin legal centre (`section5_pd_scale`, `section5_pd_centre`), the gap height bound
(`section5_pd_height_bound`). -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- Push-forward of gap patches to the product chart: the volume formula and a box bound for
integrands depending only on the horizontal variable. -/
theorem section5_pd_gap_push {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) :
    ∃ c : ℝ≥0, ∀ (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
      (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ),
      volume (section3GapSet Set.univ a Q ε R h ξ s) =
        (c : ℝ≥0∞) * volume (regionBetween (fun t => -ε / 2 + h 1 t) (fun t => ε / 2 + h 0 t)
          {t | ‖t‖ < R ∧ ‖t - ξ‖ < s}) ∧
      ∀ (F : EuclideanSpace ℝ (Fin (n - 1)) → ℝ≥0∞) (H : ℝ),
        AEMeasurable F (volume.restrict (Metric.ball ξ s)) →
        (∀ t : EuclideanSpace ℝ (Fin (n - 1)), ‖t‖ < R → ‖t - ξ‖ < s →
          -H ≤ -ε / 2 + h 1 t ∧ ε / 2 + h 0 t ≤ H) →
        ∫⁻ x in section3GapSet Set.univ a Q ε R h ξ s, F (Q (x - a)).fst ≤
          (c : ℝ≥0∞) * (ENNReal.ofReal (2 * H) * ∫⁻ t in Metric.ball ξ s, F t) := by
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) × ℝ :=
    Q.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ ℝ)
  have hL : ∀ x, L x = ((Q x).fst, (Q x).snd) := fun x => rfl
  have := L.isAddHaarMeasure_map (volume : Measure (EuclideanSpace ℝ (Fin n)))
  obtain ⟨c, hmap⟩ : ∃ c : ℝ≥0, Measure.map L volume =
      c • ((volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).prod (volume : Measure ℝ)) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  let e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - 1)) × ℝ := fun x => L (-a + x)
  have he : MeasurableEmbedding e :=
    L.toHomeomorph.measurableEmbedding.comp (measurableEmbedding_addLeft (-a))
  have hmape : Measure.map e volume =
      c • ((volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).prod (volume : Measure ℝ)) := by
    have he' : e = L ∘ (fun x => -a + x) := rfl
    rw [he', ← Measure.map_map L.continuous.measurable (measurable_const_add (-a)),
      map_add_left_eq_self, hmap]
  refine ⟨c, fun ε R h ξ s => ?_⟩
  set S := regionBetween (fun t => -ε / 2 + h 1 t) (fun t => ε / 2 + h 0 t)
    {t : EuclideanSpace ℝ (Fin (n - 1)) | ‖t‖ < R ∧ ‖t - ξ‖ < s} with hS
  have hset : section3GapSet Set.univ a Q ε R h ξ s = e ⁻¹' S := by
    ext x
    simp only [section3GapSet, hS, regionBetween, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_univ, true_and, e, hL, Set.mem_Ioo, neg_add_eq_sub]
    tauto
  refine ⟨?_, ?_⟩
  · rw [hset, ← he.map_apply, hmape, Measure.coe_nnreal_smul_apply, Measure.volume_eq_prod]
  · intro F H hF hH
    have hsub : S ⊆ Metric.ball ξ s ×ˢ Set.Ioo (-H) H := by
      rintro ⟨t, z⟩ ⟨⟨htR, htξ⟩, hz1, hz2⟩
      obtain ⟨h1, h2⟩ := hH t htR htξ
      refine ⟨?_, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        exact htξ
      · simp only at hz1
        linarith
      · simp only at hz2
        linarith
    have hF1 : AEMeasurable (fun _ : ℝ => (1 : ℝ≥0∞)) (volume.restrict (Set.Ioo (-H) H)) :=
      aemeasurable_const
    have hprod := lintegral_prod_mul hF hF1
    simp only [mul_one, one_mul, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Ioo] at hprod
    calc ∫⁻ x in section3GapSet Set.univ a Q ε R h ξ s, F (Q (x - a)).fst
        = ∫⁻ x in e ⁻¹' S, (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ => F p.1) (e x) := by
          rw [hset]
          simp only [e, hL, neg_add_eq_sub]
      _ = ∫⁻ p in S, F p.1 ∂(Measure.map e volume) := by
          rw [he.restrict_map, he.lintegral_map]
      _ = (c : ℝ≥0∞) * ∫⁻ p in S, F p.1 ∂((volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).prod
            (volume : Measure ℝ)) := by
          rw [hmape, Measure.restrict_smul, lintegral_smul_measure]
          rfl
      _ ≤ (c : ℝ≥0∞) * ∫⁻ p in Metric.ball ξ s ×ˢ Set.Ioo (-H) H, F p.1
            ∂((volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).prod (volume : Measure ℝ)) :=
          mul_le_mul_right (lintegral_mono_set hsub) _
      _ = (c : ℝ≥0∞) * (ENNReal.ofReal (2 * H) * ∫⁻ t in Metric.ball ξ s, F t) := by
          rw [← Measure.prod_restrict, hprod, mul_comm (∫⁻ t in Metric.ball ξ s, F t)]
          congr 3
          ring

/-- Facts on the legal thin scale `r = √(ε + ‖ξ‖²)/4`. -/
theorem section5_pd_scale {d : ℕ} {ε : ℝ} (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 < section3Scale ε ξ ∧ 16 * section3Scale ε ξ ^ 2 = ε + ‖ξ‖ ^ 2 ∧
      ‖ξ‖ ≤ 4 * section3Scale ε ξ ∧ ε ≤ 16 * section3Scale ε ξ ^ 2 := by
  have hq0 : 0 < ε + ‖ξ‖ ^ 2 := by positivity
  have hr0 : 0 < section3Scale ε ξ := by
    unfold section3Scale
    positivity
  have hr2 : 16 * section3Scale ε ξ ^ 2 = ε + ‖ξ‖ ^ 2 := by
    unfold section3Scale
    rw [div_pow, Real.sq_sqrt hq0.le]
    ring
  have hεr : ε ≤ 16 * section3Scale ε ξ ^ 2 := by
    have := sq_nonneg ‖ξ‖
    linarith
  have hξr : ‖ξ‖ ≤ 4 * section3Scale ε ξ := by
    have h1 : ‖ξ‖ ^ 2 ≤ (4 * section3Scale ε ξ) ^ 2 := by
      have e : (4 * section3Scale ε ξ) ^ 2 = 16 * section3Scale ε ξ ^ 2 := by ring
      rw [e]
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
  exact ⟨hr0, hr2, hξr, hεr⟩

/-- At a centre with `‖ξ‖ < R/16` and `ε ≤ R²/16`, the doubled patch lies over `B(0, R/4)`. -/
theorem section5_pd_centre {d : ℕ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ R ^ 2 / 16)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ < R / 16) :
    0 < section3Scale ε ξ ∧ 16 * section3Scale ε ξ ^ 2 = ε + ‖ξ‖ ^ 2 ∧
      ‖ξ‖ ≤ 4 * section3Scale ε ξ ∧ ε ≤ 16 * section3Scale ε ξ ^ 2 ∧
      ‖ξ‖ + 2 * section3Scale ε ξ < R / 4 := by
  obtain ⟨hr0, hr2, hξr, hεr⟩ := section5_pd_scale hε ξ
  refine ⟨hr0, hr2, hξr, hεr, ?_⟩
  have hξ0 := norm_nonneg ξ
  have hξ2 : ‖ξ‖ ^ 2 < R ^ 2 / 256 := by nlinarith
  have hR2 : 0 < R ^ 2 := by positivity
  have h2r : 2 * section3Scale ε ξ < 3 * R / 16 := by
    have h1 : (2 * section3Scale ε ξ) ^ 2 < (3 * R / 16) ^ 2 := by
      have e1 : (2 * section3Scale ε ξ) ^ 2 = (16 * section3Scale ε ξ ^ 2) / 4 := by ring
      have e2 : (3 * R / 16) ^ 2 = 9 * R ^ 2 / 256 := by ring
      rw [e1, e2, hr2]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
  linarith

/-- The shifted graphs stay in `[-H, H]`, `H = (8 + 36 c₂) r²`, over the doubled horizontal ball. -/
theorem section5_pd_height_bound {d : ℕ} {R c₁ c₂ ε : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (hc₂ : 0 < c₂) (hε : 0 < ε) {ξ : EuclideanSpace ℝ (Fin d)} (t : EuclideanSpace ℝ (Fin d))
    (htR : ‖t‖ < R) (htξ : ‖t - ξ‖ < 2 * section3Scale ε ξ) :
    -((8 + 36 * c₂) * section3Scale ε ξ ^ 2) ≤ -ε / 2 + h 1 t ∧
      ε / 2 + h 0 t ≤ (8 + 36 * c₂) * section3Scale ε ξ ^ 2 := by
  obtain ⟨hr0, hr2, hξr, hεr⟩ := section5_pd_scale hε ξ
  have ht6 : ‖t‖ ≤ 6 * section3Scale ε ξ := by
    have := norm_le_norm_add_norm_sub' t ξ
    linarith
  have ht36 : ‖t‖ ^ 2 ≤ 36 * section3Scale ε ξ ^ 2 := by
    calc ‖t‖ ^ 2 ≤ (6 * section3Scale ε ξ) ^ 2 := pow_le_pow_left₀ (norm_nonneg t) ht6 2
      _ = 36 * section3Scale ε ξ ^ 2 := by ring
  have htb : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := mem_ball_zero_iff.mpr htR
  have h0 := abs_le.mp (section3_graph_value_quadratic_bound hg hc₂ (i := 0) htb)
  have h1 := abs_le.mp (section3_graph_value_quadratic_bound hg hc₂ (i := 1) htb)
  have e : c₂ * ‖t‖ ^ 2 ≤ 36 * (c₂ * section3Scale ε ξ ^ 2) := by
    calc c₂ * ‖t‖ ^ 2 ≤ c₂ * (36 * section3Scale ε ξ ^ 2) :=
          mul_le_mul_of_nonneg_left ht36 hc₂.le
      _ = 36 * (c₂ * section3Scale ε ξ ^ 2) := by ring
  have eH : (8 + 36 * c₂) * section3Scale ε ξ ^ 2 =
      8 * section3Scale ε ξ ^ 2 + 36 * (c₂ * section3Scale ε ξ ^ 2) := by ring
  rw [eH]
  constructor
  · linarith [h1.1]
  · linarith [h0.2]

end PaperFormalization.Internal
