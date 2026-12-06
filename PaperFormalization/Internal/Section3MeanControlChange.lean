module

public import PaperFormalization.Internal.Section3MeanControlSlice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.DefEqTransformations

/-! # Section 3 mean control: change of variables to the fibre chart

Part of the proof of `section3_mean_control`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- The flattening map sends the fibre cylinder over `A ⊆ ball 0 R` onto the gap over `A`. -/
theorem section3MC_image_eq {n : ℕ} {ε R c₁ c₂ : ℝ} (hn : 2 ≤ n) (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → E (n - 1) → ℝ) (hgeom : section3_graph_geometry R c₁ c₂ h)
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {A : Set (E (n - 1))} (hA : A ⊆ Metric.ball 0 R) :
    section4FlatteningMap ε (h 0) (h 1) a Q '' (fibreCoordinateEquiv Q ⁻¹' (A ×ˢ Ioo (-ε) ε)) =
      {x | x ∈ section3GapSet univ a Q ε R h 0 R ∧ (Q (x - a)).fst ∈ A} := by
  have hmaps := section3C1_anchor_map_mapsTo hn hε hc₁ h hgeom a Q
  have himaps := section3C1_anchor_inv_mapsTo hn hε hc₁ h hgeom a Q
  have hright := section3C1_anchor_rightInvOn hε hc₁ h hgeom a Q
  rw [section3C1_flatteningW_eq] at hmaps himaps hright
  ext x
  simp only [mem_image, mem_preimage, fibreCoordinateEquiv_apply, mem_prod, mem_Ioo, mem_setOf_eq]
  constructor
  · rintro ⟨y, ⟨hyA, hy1, hy2⟩, rfl⟩
    have hyY : y ∈ section4FlatteningY Q ε R := by
      refine ⟨?_, abs_lt.mpr ⟨hy1, hy2⟩⟩
      simpa [Metric.mem_ball, dist_zero_right] using hA hyA
    refine ⟨hmaps hyY, ?_⟩
    rw [section4FlatteningMap_chart]
    exact hyA
  · rintro ⟨hxW, hxA⟩
    refine ⟨section4FlatteningInv ε (h 0) (h 1) a Q x, ?_, hright hxW⟩
    have hyY := himaps hxW
    have h2 := abs_lt.mp hyY.2
    refine ⟨?_, h2⟩
    rw [section4FlatteningInv_chart]
    exact hxA

theorem section3MC_change {n : ℕ} {ε R c₁ c₂ : ℝ} (hn : 2 ≤ n) (hε : 0 < ε)
    (hc₁ : 0 < c₁) (h : Fin 2 → E (n - 1) → ℝ) (hgeom : section3_graph_geometry R c₁ c₂ h)
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {A : Set (E (n - 1))} (hAm : MeasurableSet A) (hA : A ⊆ Metric.ball 0 R) :
    (∀ f : E n → ℝ,
      IntegrableOn f {x | x ∈ section3GapSet univ a Q ε R h 0 R ∧ (Q (x - a)).fst ∈ A} ↔
      Integrable (fun p => (ε + h 0 p.1 - h 1 p.1) / (2 * ε) *
        f (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p))))
        (((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)).restrict
          (A ×ˢ Ioo (-ε) ε))) ∧
    (∀ f : E n → ℝ,
      ∫ x in {x | x ∈ section3GapSet univ a Q ε R h 0 R ∧ (Q (x - a)).fst ∈ A}, f x =
      ∫ p, (ε + h 0 p.1 - h 1 p.1) / (2 * ε) *
        f (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p)))
        ∂(((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)).restrict
          (A ×ˢ Ioo (-ε) ε))) ∧
    (∀ f : E n → ℝ≥0∞,
      ∫⁻ x in {x | x ∈ section3GapSet univ a Q ε R h 0 R ∧ (Q (x - a)).fst ∈ A}, f x =
      ∫⁻ p, ENNReal.ofReal ((ε + h 0 p.1 - h 1 p.1) / (2 * ε)) *
        f (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p)))
        ∂(((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)).restrict
          (A ×ˢ Ioo (-ε) ε))) := by
  have hs : MeasurableSet (A ×ˢ Ioo (-ε) ε) := hAm.prod measurableSet_Ioo
  have hYA : MeasurableSet (fibreCoordinateEquiv Q ⁻¹' (A ×ˢ Ioo (-ε) ε)) :=
    hs.preimage (fibreCoordinateEquiv Q).measurable
  have hYsub : fibreCoordinateEquiv Q ⁻¹' (A ×ˢ Ioo (-ε) ε) ⊆ section4FlatteningY Q ε R := by
    intro y hy
    simp only [mem_preimage, fibreCoordinateEquiv_apply, mem_prod, mem_Ioo] at hy
    refine ⟨?_, abs_lt.mpr hy.2⟩
    simpa [Metric.mem_ball, dist_zero_right] using hA hy.1
  have himage := section3MC_image_eq hn hε hc₁ h hgeom a Q hA
  have hC1 := section3C1_graph_contDiffOn h hgeom
  have hdiff := (section3C1_anchor_map_contDiffOn (ε := ε) (R := R) h hgeom a Q).differentiableOn
    one_ne_zero
  have hYopen : IsOpen (section4FlatteningY Q ε R) := section4FlatteningY_isOpen Q
  have hder : ∀ y ∈ fibreCoordinateEquiv Q ⁻¹' (A ×ˢ Ioo (-ε) ε),
      HasFDerivWithinAt (section4FlatteningMap ε (h 0) (h 1) a Q)
        (fderiv ℝ (section4FlatteningMap ε (h 0) (h 1) a Q) y)
        (fibreCoordinateEquiv Q ⁻¹' (A ×ˢ Ioo (-ε) ε)) y := by
    intro y hy
    exact ((hdiff y (hYsub hy)).differentiableAt
      (hYopen.mem_nhds (hYsub hy))).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (section4FlatteningMap ε (h 0) (h 1) a Q)
      (fibreCoordinateEquiv Q ⁻¹' (A ×ˢ Ioo (-ε) ε)) :=
    ((section3C1_anchor_leftInvOn hε hc₁ h hgeom a Q).mono hYsub).injOn
  have hdet (y : E n) (hy : y ∈ fibreCoordinateEquiv Q ⁻¹' (A ×ˢ Ioo (-ε) ε)) :
      |(fderiv ℝ (section4FlatteningMap ε (h 0) (h 1) a Q) y).det| =
        (ε + h 0 (Q y).fst - h 1 (Q y).fst) / (2 * ε) := by
    have hdt := section3C1FlatteningMap_det hε hc₁ (h 0) (h 1) hC1.1 hC1.2
      (section3C1_geometry_pair h hgeom) a Q (hYsub hy)
    change (fderiv ℝ (section4FlatteningMap ε (h 0) (h 1) a Q) y).det = _ at hdt
    rw [hdt]
    have ht : (Q y).fst ∈ Metric.ball 0 R := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (hYsub hy).1
    have hgap := hgeom.2.1 (Q y).fst ht
    have hdpos : 0 < section4FlatteningDelta ε (h 0) (h 1) (Q y).fst := by
      dsimp [section4FlatteningDelta]
      nlinarith [mul_nonneg hc₁.le (sq_nonneg ‖(Q y).fst‖)]
    rw [abs_of_pos (div_pos hdpos (mul_pos (by norm_num) hε))]
    rfl
  have hmp := fibreCoordinateEquiv_restrict_measurePreserving Q hs
  have hesymm (y : E n) : Q.symm (WithLp.toLp 2 (fibreCoordinateEquiv Q y)) = y := by
    change Q.symm (Q y) = y
    exact Q.symm_apply_apply y
  refine ⟨?_, ?_, ?_⟩
  · intro f
    rw [← himage, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hYA hder hinj f]
    have hEq : (fun y => |(fderiv ℝ (section4FlatteningMap ε (h 0) (h 1) a Q) y).det| •
        f (section4FlatteningMap ε (h 0) (h 1) a Q y)) =ᵐ[volume.restrict
          (fibreCoordinateEquiv Q ⁻¹' (A ×ˢ Ioo (-ε) ε))]
        (fun y => (fun p : E (n - 1) × ℝ => (ε + h 0 p.1 - h 1 p.1) / (2 * ε) *
          f (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p))))
            (fibreCoordinateEquiv Q y)) := by
      filter_upwards [ae_restrict_mem hYA] with y hy
      rw [hdet y hy, smul_eq_mul, hesymm]
      rfl
    rw [IntegrableOn, integrable_congr hEq]
    exact hmp.integrable_comp_emb (fibreCoordinateEquiv Q).measurableEmbedding
      (g := fun p : E (n - 1) × ℝ => (ε + h 0 p.1 - h 1 p.1) / (2 * ε) *
        f (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p))))
  · intro f
    rw [← himage, integral_image_eq_integral_abs_det_fderiv_smul volume hYA hder hinj f]
    have hEq : (fun y => |(fderiv ℝ (section4FlatteningMap ε (h 0) (h 1) a Q) y).det| •
        f (section4FlatteningMap ε (h 0) (h 1) a Q y)) =ᵐ[volume.restrict
          (fibreCoordinateEquiv Q ⁻¹' (A ×ˢ Ioo (-ε) ε))]
        (fun y => (fun p : E (n - 1) × ℝ => (ε + h 0 p.1 - h 1 p.1) / (2 * ε) *
          f (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p))))
            (fibreCoordinateEquiv Q y)) := by
      filter_upwards [ae_restrict_mem hYA] with y hy
      rw [hdet y hy, smul_eq_mul, hesymm]
      rfl
    rw [integral_congr_ae hEq]
    exact hmp.integral_comp (fibreCoordinateEquiv Q).measurableEmbedding
      (fun p : E (n - 1) × ℝ => (ε + h 0 p.1 - h 1 p.1) / (2 * ε) *
        f (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p))))
  · intro f
    rw [← himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hYA hder hinj f]
    have hEq : (fun y => ENNReal.ofReal |(fderiv ℝ (section4FlatteningMap ε (h 0) (h 1) a Q)
        y).det| * f (section4FlatteningMap ε (h 0) (h 1) a Q y)) =ᵐ[volume.restrict
          (fibreCoordinateEquiv Q ⁻¹' (A ×ˢ Ioo (-ε) ε))]
        (fun y => (fun p : E (n - 1) × ℝ => ENNReal.ofReal ((ε + h 0 p.1 - h 1 p.1) / (2 * ε)) *
          f (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p))))
            (fibreCoordinateEquiv Q y)) := by
      filter_upwards [ae_restrict_mem hYA] with y hy
      rw [hdet y hy, hesymm]
      rfl
    rw [lintegral_congr_ae hEq]
    exact hmp.lintegral_comp_emb (fibreCoordinateEquiv Q).measurableEmbedding
      (fun p : E (n - 1) × ℝ => ENNReal.ofReal ((ε + h 0 p.1 - h 1 p.1) / (2 * ε)) *
        f (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p))))

end PaperFormalization.Internal
