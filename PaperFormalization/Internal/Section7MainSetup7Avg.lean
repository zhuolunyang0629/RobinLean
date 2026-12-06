module

public import PaperFormalization.Internal.Section4FlatteningAnchor
public import PaperFormalization.Internal.Section5UHReducedPointwise
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Theorem 1.2, setup step: the fibre average

The fibre average `t ↦ (2ε)⁻¹ ∫_{-ε}^{ε} V(X(t, z)) dz` of a continuous function `V` on the gap chart is
continuous on the chart ball (dominated convergence; `X` maps the open cylinder into the gap set), bounded by
`sup |V|`, and attained on every fibre (intermediate values between a point below and a point above the
average). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff
open PaperFormalization PaperFormalization.Section4

namespace PaperFormalization.Internal

/-- Continuity of the fibre map `(t, z) ↦ V(X(t, z))` in each variable, and `X(t, z) ∈ S`. -/
theorem section7_setup7_fibre_cont {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (S : Set (EuclideanSpace ℝ (Fin n))) (hS : S = section4FlatteningAnchorW a Q ε R h)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (hV : ContinuousOn V S) :
    (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, ∀ z ∈ Set.Ioo (-ε) ε,
      section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))) ∈ S) ∧
    (∀ z ∈ Set.Ioo (-ε) ε, ContinuousOn
      (fun t => V (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z)))))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)) ∧
    (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, ContinuousOn
      (fun z => V (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z)))))
      (Set.Ioo (-ε) ε)) := by
  have hY : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, ∀ z ∈ Set.Ioo (-ε) ε,
      Q.symm (WithLp.toLp 2 (t, z)) ∈ section4FlatteningAnchorY Q ε R := by
    intro t ht z hz
    show ‖(Q (Q.symm (WithLp.toLp 2 (t, z)))).fst‖ < R ∧
      |(Q (Q.symm (WithLp.toLp 2 (t, z)))).snd| < ε
    simp only [LinearIsometryEquiv.apply_symm_apply]
    exact ⟨mem_ball_zero_iff.1 ht, abs_lt.2 ⟨hz.1, hz.2⟩⟩
  have hmaps : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, ∀ z ∈ Set.Ioo (-ε) ε,
      section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))) ∈ S := by
    intro t ht z hz
    rw [hS]
    exact section4FlatteningAnchor_map_mapsTo hn hε hR hc₁ hc₂ h hgeom a Q (hY t ht z hz)
  have hXc : ContinuousOn (section4FlatteningAnchorX ε h a Q) (section4FlatteningAnchorY Q ε R) :=
    (section4FlatteningAnchor_map_contDiffOn hn hε hR hc₁ hc₂ h hgeom a Q).continuousOn
  refine ⟨hmaps, fun z hz => ?_, fun t ht => ?_⟩
  · have hc : Continuous fun t : EuclideanSpace ℝ (Fin (n - 1)) => Q.symm (WithLp.toLp 2 (t, z)) :=
      Q.symm.continuous.comp ((WithLp.prod_continuous_toLp 2 _ _).comp
        (continuous_id.prodMk continuous_const))
    exact hV.comp (hXc.comp hc.continuousOn fun t ht => hY t ht z hz) fun t ht => hmaps t ht z hz
  · have hc : Continuous fun z : ℝ => Q.symm (WithLp.toLp 2 (t, z)) :=
      Q.symm.continuous.comp ((WithLp.prod_continuous_toLp 2 _ _).comp
        (continuous_const.prodMk continuous_id))
    exact hV.comp (hXc.comp hc.continuousOn fun z hz => hY t ht z hz) fun z hz => hmaps t ht z hz

/-- The fibre average of a bounded function continuous in each variable: continuous, bounded, attained. -/
theorem section7_setup7_avg {d : ℕ} {ε K : ℝ} (hε : 0 < ε)
    (S : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hct : ∀ z ∈ Set.Ioo (-ε) ε, ContinuousOn (fun t => f t z) S)
    (hcz : ∀ t ∈ S, ContinuousOn (f t) (Set.Ioo (-ε) ε))
    (hbd : ∀ t ∈ S, ∀ z ∈ Set.Ioo (-ε) ε, |f t z| ≤ K) :
    ContinuousOn (fun t => (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, f t z) S ∧
    ∀ t ∈ S, |(2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, f t z| ≤ K ∧
      ∃ z ∈ Set.Ioo (-ε) ε, f t z = (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, f t z := by
  have hmeas : ∀ t ∈ S, AEStronglyMeasurable (f t) (volume.restrict (Set.Ioo (-ε) ε)) :=
    fun t ht => (hcz t ht).aestronglyMeasurable measurableSet_Ioo
  have hbd' : ∀ t ∈ S, ∀ᵐ z ∂(volume.restrict (Set.Ioo (-ε) ε)), ‖f t z‖ ≤ K := by
    intro t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [Real.norm_eq_abs]
    exact hbd t ht z hz
  refine ⟨?_, fun t ht => ⟨?_, ?_⟩⟩
  · refine continuousOn_const.mul ?_
    refine continuousOn_of_dominated (bound := fun _ => K) hmeas hbd' (integrable_const K) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz using hct z hz
  · have := section5_rd_avg_le hε (f t) (hbd' t ht)
    rwa [smul_eq_mul, Real.norm_eq_abs] at this
  · have hint : IntegrableOn (f t) (Set.Ioo (-ε) ε) volume :=
      (integrable_const K).mono' (hmeas t ht) (hbd' t ht)
    have hμ0 : volume (Set.Ioo (-ε) ε) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
    have hμ1 : volume (Set.Ioo (-ε) ε) ≠ ⊤ := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    have hav : ⨍ z in Set.Ioo (-ε) ε, f t z = (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, f t z := by
      rw [setAverage_eq, Real.volume_real_Ioo_of_le (by linarith : -ε ≤ ε), smul_eq_mul,
        show ε - -ε = 2 * ε by ring]
    obtain ⟨z1, hz1, h1⟩ := exists_le_setAverage hμ0 hμ1 hint
    obtain ⟨z2, hz2, h2⟩ := exists_setAverage_le hμ0 hμ1 hint
    rw [hav] at h1 h2
    obtain ⟨z, hz, hzeq⟩ := isPreconnected_Ioo.intermediate_value₂ hz1 hz2 (hcz t ht)
      continuousOn_const h1 h2
    exact ⟨z, hz, hzeq⟩

end PaperFormalization.Internal

end
