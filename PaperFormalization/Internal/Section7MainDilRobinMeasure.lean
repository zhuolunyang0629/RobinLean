module

public import PaperFormalization.Internal.Section5ReducedDilationMeasure
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Topology.Algebra.ConstMulAction

/-! # The Robin dilation statement, measure part: the dilation `x ↦ s • x` on volume and on `𝓗^{m}`

For `s > 0`: preimages/images of sets and frontiers under the dilation, the push-forward of restricted
`𝓗^{m}` (`= (s^m)⁻¹ • 𝓗^{m}` restricted to the image), and the resulting change of variables for
integrals and almost-everywhere statements on `𝓗^{m}`-restricted and volume-restricted measures. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

/-- The dilation by `s > 0` pulls `s • W` back to `W`. -/
theorem section7_dilrobin_preimage_image {d : ℕ} (s : ℝ) (hs : 0 < s)
    (W : Set (EuclideanSpace ℝ (Fin d))) :
    (fun x : EuclideanSpace ℝ (Fin d) => s • x) ⁻¹' ((fun x => s • x) '' W) = W :=
  Set.preimage_image_eq W (smul_right_injective _ hs.ne')

/-- If `W' = s • W`, the dilation pulls `∂W'` back to `∂W`. -/
theorem section7_dilrobin_preimage_frontier {d : ℕ} (s : ℝ) (hs : 0 < s)
    (W W' : Set (EuclideanSpace ℝ (Fin d))) (hW' : W' = (fun x => s • x) '' W) :
    (fun x : EuclideanSpace ℝ (Fin d) => s • x) ⁻¹' frontier W' = frontier W := by
  rw [hW', ← (isHomeomorph_smul₀ hs.ne').image_frontier W]
  exact section7_dilrobin_preimage_image s hs _

/-- If `W' = s • W`, the dilation pulls `W'` back to `W`. -/
theorem section7_dilrobin_preimage {d : ℕ} (s : ℝ) (hs : 0 < s)
    (W W' : Set (EuclideanSpace ℝ (Fin d))) (hW' : W' = (fun x => s • x) '' W) :
    (fun x : EuclideanSpace ℝ (Fin d) => s • x) ⁻¹' W' = W := by
  rw [hW']
  exact section7_dilrobin_preimage_image s hs _

/-- Push-forward of `𝓗^{m}` under the dilation by `s > 0`. -/
theorem section7_dilrobin_hausdorff_map (d m : ℕ) (s : ℝ) (hs : 0 < s) :
    (Measure.euclideanHausdorffMeasure m : Measure (EuclideanSpace ℝ (Fin d))).map
        (fun t => s • t) =
      ((‖s‖₊ ^ m : ℝ≥0) : ℝ≥0∞)⁻¹ • Measure.euclideanHausdorffMeasure m := by
  have hf : Measurable (fun t : EuclideanSpace ℝ (Fin d) => s • t) :=
    (continuous_const_smul s).measurable
  ext A hA
  rw [Measure.map_apply hf hA, Measure.smul_apply]
  have hhom : (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) s :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = (fun t => s • t) := by
    funext t
    simp only [AffineMap.homothety_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
  have h := euclideanHausdorffMeasure_homothety_preimage m
    (0 : EuclideanSpace ℝ (Fin d)) hs.ne' A
  rw [hhom] at h
  rw [h, inv_pow]
  simp only [ENNReal.smul_def, smul_eq_mul]
  rw [ENNReal.coe_inv (pow_ne_zero _ (by simpa using hs.ne'))]

/-- Push-forward of restricted `𝓗^{m}` under the dilation. -/
theorem section7_dilrobin_hausdorff_map_restrict (d m : ℕ) (s : ℝ) (hs : 0 < s)
    (T : Set (EuclideanSpace ℝ (Fin d))) :
    ((Measure.euclideanHausdorffMeasure m : Measure (EuclideanSpace ℝ (Fin d))).restrict
        ((fun t : EuclideanSpace ℝ (Fin d) => s • t) ⁻¹' T)).map (fun t => s • t) =
      ((‖s‖₊ ^ m : ℝ≥0) : ℝ≥0∞)⁻¹ •
        (Measure.euclideanHausdorffMeasure m : Measure (EuclideanSpace ℝ (Fin d))).restrict T := by
  rw [← (section5_dilation_measurableEmbedding d s hs).restrict_map,
    section7_dilrobin_hausdorff_map d m s hs, Measure.restrict_smul]

/-- Change of variables for `𝓗^{m}`-restricted integrals under the dilation. -/
theorem section7_dilrobin_hausdorff_integral (d m : ℕ) (s : ℝ) (hs : 0 < s)
    (T : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y, f y ∂((Measure.euclideanHausdorffMeasure m :
        Measure (EuclideanSpace ℝ (Fin d))).restrict T) =
      s ^ m * ∫ x, f (s • x) ∂((Measure.euclideanHausdorffMeasure m :
        Measure (EuclideanSpace ℝ (Fin d))).restrict
          ((fun t : EuclideanSpace ℝ (Fin d) => s • t) ⁻¹' T)) := by
  rw [← (section5_dilation_measurableEmbedding d s hs).integral_map,
    section7_dilrobin_hausdorff_map_restrict d m s hs T, integral_smul_measure, smul_eq_mul,
    ← mul_assoc]
  have hc : (((‖s‖₊ ^ m : ℝ≥0) : ℝ≥0∞)⁻¹).toReal = (s ^ m)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.coe_toReal, NNReal.coe_pow, coe_nnnorm, Real.norm_eq_abs,
      abs_of_pos hs]
  rw [hc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]

/-- Almost-everywhere statements on `𝓗^{m}`-restricted measures pull back along the dilation. -/
theorem section7_dilrobin_hausdorff_ae_pullback (d m : ℕ) (s : ℝ) (hs : 0 < s)
    (T : Set (EuclideanSpace ℝ (Fin d))) {p : EuclideanSpace ℝ (Fin d) → Prop}
    (h : ∀ᵐ y ∂((Measure.euclideanHausdorffMeasure m :
        Measure (EuclideanSpace ℝ (Fin d))).restrict T), p y) :
    ∀ᵐ x ∂((Measure.euclideanHausdorffMeasure m : Measure (EuclideanSpace ℝ (Fin d))).restrict
        ((fun t : EuclideanSpace ℝ (Fin d) => s • t) ⁻¹' T)), p (s • x) := by
  have h' : ∀ᵐ y ∂(((Measure.euclideanHausdorffMeasure m :
      Measure (EuclideanSpace ℝ (Fin d))).restrict
        ((fun t : EuclideanSpace ℝ (Fin d) => s • t) ⁻¹' T)).map (fun t => s • t)), p y := by
    rw [section7_dilrobin_hausdorff_map_restrict d m s hs T]
    exact Measure.ae_smul_measure h _
  exact ((section5_dilation_measurableEmbedding d s hs).ae_map_iff).mp h'

/-- Almost-everywhere statements at dilated points push forward along the dilation. -/
theorem section7_dilrobin_hausdorff_ae_push (d m : ℕ) (s : ℝ) (hs : 0 < s)
    (T : Set (EuclideanSpace ℝ (Fin d))) {p : EuclideanSpace ℝ (Fin d) → Prop}
    (h : ∀ᵐ x ∂((Measure.euclideanHausdorffMeasure m : Measure (EuclideanSpace ℝ (Fin d))).restrict
        ((fun t : EuclideanSpace ℝ (Fin d) => s • t) ⁻¹' T)), p (s • x)) :
    ∀ᵐ y ∂((Measure.euclideanHausdorffMeasure m :
        Measure (EuclideanSpace ℝ (Fin d))).restrict T), p y := by
  have h' := ((section5_dilation_measurableEmbedding d s hs).ae_map_iff (p := p)).mpr h
  rw [section7_dilrobin_hausdorff_map_restrict d m s hs T] at h'
  have hc : ((‖s‖₊ ^ m : ℝ≥0) : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top
  exact (Measure.ae_ennreal_smul_measure_iff hc).mp h'

/-- Volume-restricted almost-everywhere statements pull back along the dilation. -/
theorem section7_dilrobin_volume_ae_pullback (d : ℕ) (s : ℝ) (hs : 0 < s)
    (T : Set (EuclideanSpace ℝ (Fin d))) {p : EuclideanSpace ℝ (Fin d) → Prop}
    (h : ∀ᵐ y ∂(volume.restrict T), p y) :
    ∀ᵐ x ∂(volume.restrict ((fun t : EuclideanSpace ℝ (Fin d) => s • t) ⁻¹' T)), p (s • x) := by
  have h' : ∀ᵐ y ∂((volume.restrict ((fun t : EuclideanSpace ℝ (Fin d) => s • t) ⁻¹' T)).map
      (fun t => s • t)), p y := by
    rw [section5_dilation_map_restrict d s hs T]
    exact Measure.ae_smul_measure h _
  exact ((section5_dilation_measurableEmbedding d s hs).ae_map_iff).mp h'

/-- Change of variables for volume-restricted integrals under the dilation. -/
theorem section7_dilrobin_volume_integral (d : ℕ) (s : ℝ) (hs : 0 < s)
    (T : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y, f y ∂(volume.restrict T) =
      s ^ d * ∫ x, f (s • x) ∂(volume.restrict
        ((fun t : EuclideanSpace ℝ (Fin d) => s • t) ⁻¹' T)) := by
  rw [section5_dilation_integral d s hs T f, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]

end PaperFormalization.Internal

end
