module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import PaperFormalization.Internal.Section5SphereScaling
public import PaperFormalization.Internal.Section5SphereCone
public import PaperFormalization.Internal.Section5SphereBallPolar

set_option autoImplicit false

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped NNReal ENNReal Pointwise

namespace PaperFormalization.Internal

/-- The raw angular integral equals cone mass times the frozen spherical second moment. -/
theorem section5_sphere_cone_lintegral_sq (d : ℕ) (hd : 1 ≤ d)
    (r : ℝ) (hr : 0 < r) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hv : AEStronglyMeasurable v
      (PaperFormalization.Section5.section5SphereProbability d hd r hr)) :
    (∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ‖v (r • (θ : EuclideanSpace ℝ (Fin d)))‖ₑ ^ (2 : ℝ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) =
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ) *
      eLpNorm v 2 (PaperFormalization.Section5.section5SphereProbability d hd r hr) ^ (2 : ℝ) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let ν := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  let ρ := (ν univ)⁻¹ • ν
  have hν0 : ν univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero volume)
  have hν : ν univ • ρ = ν := by
    dsimp [ρ]
    rw [smul_smul, ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ), one_smul]
  have he : MeasurableEmbedding (fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      r • (θ : EuclideanSpace ℝ (Fin d))) :=
    (measurableEmbedding_const_smul₀ hr.ne').comp
      (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet)
  have hmap : Measure.map (fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      r • (θ : EuclideanSpace ℝ (Fin d))) ρ =
      PaperFormalization.Section5.section5SphereProbability d hd r hr := by
    change Measure.map ((fun x : EuclideanSpace ℝ (Fin d) => r • x) ∘
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → _)) ρ = _
    rw [← Measure.map_map (continuous_const_smul r).measurable measurable_subtype_coe,
      section5_sphere_cone_identification d hd, section5_sphere_scaling d hd r hr]
  calc
    _ = ν univ * ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖v (r • (θ : EuclideanSpace ℝ (Fin d)))‖ₑ ^ (2 : ℝ) ∂ρ := by
      conv_lhs =>
        change ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ‖v (r • (θ : EuclideanSpace ℝ (Fin d)))‖ₑ ^ (2 : ℝ) ∂ν
        rw [← hν]
      rw [lintegral_smul_measure, smul_eq_mul]
    _ = ν univ * ∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ)
        ∂PaperFormalization.Section5.section5SphereProbability d hd r hr := by
      rw [← hmap, he.lintegral_map]
    _ = _ := by
      congr 1
      simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hv).symm

end PaperFormalization.Internal

namespace PaperFormalization.Internal

/-- S07: the full family of spherical L² estimates controls the ball L² norm. -/
theorem section5_sphere_to_ball (d : ℕ) (hd : 1 ≤ d) (R ε A β : ℝ)
    (_hR : 0 < R) (hε : 0 < ε) (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hvcont : ContinuousOn v (ball 0 R))
    (hv : MemLp v 2 (volume.restrict (ball 0 R)))
    (hs : ∀ (r : ℝ) (hr : 0 < r), r < R →
      eLpNorm v 2 (PaperFormalization.Section5.section5SphereProbability d hd r hr) ≤
        ENNReal.ofReal (A * (ε + r ^ 2) ^ (β / 2))) :
    eLpNorm v 2 (volume.restrict (ball 0 R)) ≤
      ENNReal.ofReal (A * (ε + R ^ 2) ^ (β / 2)) *
        (volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)) ^ (1 / 2 : ℝ) := by
  classical
  let C : ℝ≥0∞ := ENNReal.ofReal (A * (ε + R ^ 2) ^ (β / 2))
  let w := (ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator v
  have hw : Measurable w :=
    hvcont.measurable_piecewise continuousOn_const isOpen_ball.measurableSet
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => ‖w x‖ₑ ^ (2 : ℝ)
  have hf : Measurable f := hw.enorm.pow_const _
  have hangular (r : ℝ) (hr : 0 < r) (hrR : r < R) :
      (∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        f (r • (θ : EuclideanSpace ℝ (Fin d)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) ≤
        C ^ (2 : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ := by
    have hmono : A * (ε + r ^ 2) ^ (β / 2) ≤ A * (ε + R ^ 2) ^ (β / 2) := by
      apply mul_le_mul_of_nonneg_left _ hA
      exact Real.rpow_le_rpow (by positivity)
        (add_le_add le_rfl (pow_le_pow_left₀ hr.le hrR.le 2)) (by positivity)
    have hb : eLpNorm v 2
        (PaperFormalization.Section5.section5SphereProbability d hd r hr) ≤ C :=
      (hs r hr hrR).trans (ENNReal.ofReal_le_ofReal hmono)
    have hm : AEStronglyMeasurable v
        (PaperFormalization.Section5.section5SphereProbability d hd r hr) :=
      aestronglyMeasurable_of_eLpNorm_ne_top (lt_of_le_of_lt hb ENNReal.ofReal_lt_top).ne
    have hmem (θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
        r • (θ : EuclideanSpace ℝ (Fin d)) ∈ ball 0 R := by
      simpa only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        mem_sphere_zero_iff_norm.mp θ.property, mul_one] using hrR
    calc
      _ = ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ‖v (r • (θ : EuclideanSpace ℝ (Fin d)))‖ₑ ^ (2 : ℝ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
        apply lintegral_congr
        intro θ
        simp only [f, w, indicator_of_mem (hmem θ)]
      _ = _ := section5_sphere_cone_lintegral_sq d hd r hr v hm
      _ ≤ _ := by
        rw [mul_comm (C ^ (2 : ℝ))]
        exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hb (by norm_num))
  have hbound := section5_lintegral_ball_le d hd R f hf (C ^ (2 : ℝ))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hangular
  have heq : (∫⁻ x in ball 0 R, ‖v x‖ₑ ^ (2 : ℝ) ∂volume) =
      ∫⁻ x in ball 0 R, f x ∂volume := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    simp only [f, w, indicator_of_mem hx]
  calc
    eLpNorm v 2 (volume.restrict (ball 0 R)) =
        (∫⁻ x in ball 0 R, ‖v x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) := by
      simpa using eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hv.aestronglyMeasurable
    _ ≤ (C ^ (2 : ℝ) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (heq.trans_le hbound) (by norm_num)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      norm_num [C]

end PaperFormalization.Internal

end
