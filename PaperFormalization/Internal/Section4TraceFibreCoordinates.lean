module

public import PaperFormalization.Internal.Section4FlatteningAnchor
public import PaperFormalization.Internal.Section4FibreAveraging
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Section 4 trace fibres: Coordinates

The top cylinder endpoint is face 0 and the bottom is face 1. Product-coordinate measure
transport also preserves convergence of the vertical gradient component.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology ContDiff NNReal ENNReal
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

theorem section4FlatteningAnchorX_fibre {n : ℕ} {R : ℝ} (ε : ℝ)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (t : Section4FlatteningE (n - 1)) (z : ℝ) :
    section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))) =
      a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + (h 1).val t +
          (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε))) := by
  simp only [section4FlatteningAnchorX, Q.apply_symm_apply,
    WithLp.toLp_fst, WithLp.toLp_snd]

theorem section4FlatteningAnchorX_top {n : ℕ} {R ε : ℝ} (hε : 0 < ε)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (t : Section4FlatteningE (n - 1)) :
    section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, ε))) =
      a + Q.symm (WithLp.toLp 2 (t, ε / 2 + (h 0).val t)) := by
  rw [section4FlatteningAnchorX_fibre]
  have hheight : -ε / 2 + (h 1).val t +
      (ε + (h 0).val t - (h 1).val t) * (ε + ε) / (2 * ε) = ε / 2 + (h 0).val t := by
    field_simp [ne_of_gt hε]
    ring
  rw [hheight]

theorem section4FlatteningAnchorX_bottom {n : ℕ} {R : ℝ} (ε : ℝ)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (t : Section4FlatteningE (n - 1)) :
    section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, -ε))) =
      a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + (h 1).val t)) := by
  rw [section4FlatteningAnchorX_fibre]
  simp only [neg_add_cancel, mul_zero, zero_div, add_zero]

theorem continuous_section4FlatteningAnchorX_fibre {n : ℕ} {R : ℝ} (ε : ℝ)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (t : Section4FlatteningE (n - 1)) :
    Continuous (fun z => section4FlatteningAnchorX ε h a Q
      (Q.symm (WithLp.toLp 2 (t, z)))) := by
  simp_rw [section4FlatteningAnchorX_fibre]
  exact continuous_const.add (Q.symm.continuous.comp
    ((WithLp.prod_continuous_toLp 2 _ _).comp
      (continuous_const.prodMk
        (continuous_const.add ((continuous_const.mul
          (continuous_id.add continuous_const)).div_const (2 * ε))))))

theorem section4_fibreChart_measurePreserving {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (R ε : ℝ) :
    MeasurePreserving (fun p : E (n - 1) × ℝ => Q.symm (WithLp.toLp 2 p))
      ((volume.restrict (Metric.ball 0 R)).prod (volume.restrict (Ioo (-ε) ε)))
      (volume.restrict {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) := by
  have h := MeasurePreserving.symm (fibreCoordinateEquiv Q)
    (fibreCoordinateEquiv_restrict_measurePreserving Q
      (s := Metric.ball (0 : E (n - 1)) R ×ˢ Ioo (-ε) ε)
      (Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo))
  rw [fibreCylinder_preimage Q R ε, ← Measure.prod_restrict] at h
  exact h

theorem section4_ae_fibre_eq_of_ae_cylinder {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (R ε : ℝ)
    {f g : E n → ℝ}
    (hfg : f =ᵐ[volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}] g) :
    ∀ᵐ t ∂volume.restrict (Metric.ball (0 : E (n - 1)) R),
      (fun z => f (Q.symm (WithLp.toLp 2 (t, z)))) =ᵐ[volume.restrict (Ioo (-ε) ε)]
        (fun z => g (Q.symm (WithLp.toLp 2 (t, z)))) := by
  exact Measure.ae_ae_of_ae_prod
    ((section4_fibreChart_measurePreserving Q R ε).quasiMeasurePreserving.ae_eq_comp hfg)

theorem tendsto_eLpNorm_fibre_vertical_zero {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (R ε : ℝ)
    (G : ℕ → E n → E n)
    (hG : ∀ k, MemLp (G k) 2 (volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}))
    (hlim : Tendsto (fun k => (eLpNorm (G k) 2 (volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε})).toReal) atTop (𝓝 0)) :
    Tendsto (fun k => (eLpNorm
      (fun p : E (n - 1) × ℝ => (Q (G k (Q.symm (WithLp.toLp 2 p)))).snd) 2
      ((volume.restrict (Metric.ball 0 R)).prod (volume.restrict (Ioo (-ε) ε)))).toReal)
      atTop (𝓝 0) := by
  have hchart := section4_fibreChart_measurePreserving Q R ε
  have hGp (k : ℕ) := (hG k).comp_measurePreserving hchart
  have hsp (k : ℕ) := ((hGp k).continuousLinearMap_comp
    Q.toContinuousLinearEquiv.toContinuousLinearMap).prodLp_snd
  have hlimp : Tendsto (fun k => (eLpNorm
      (fun p : E (n - 1) × ℝ => G k (Q.symm (WithLp.toLp 2 p))) 2
      ((volume.restrict (Metric.ball 0 R)).prod (volume.restrict (Ioo (-ε) ε)))).toReal)
      atTop (𝓝 0) := by
    have heq (k : ℕ) : eLpNorm
        (fun p : E (n - 1) × ℝ => G k (Q.symm (WithLp.toLp 2 p))) 2
        ((volume.restrict (Metric.ball 0 R)).prod (volume.restrict (Ioo (-ε) ε))) =
        eLpNorm (G k) 2 (volume.restrict
          {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) :=
      eLpNorm_comp_measurePreserving (hG k).aestronglyMeasurable hchart
    simpa only [heq] using hlim
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _ hlimp
  intro k
  apply ENNReal.toReal_mono (hGp k).eLpNorm_ne_top
  apply eLpNorm_mono_ae (hsp k).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun p =>
    (WithLp.norm_snd_le (E (n - 1)) (Q (G k (Q.symm (WithLp.toLp 2 p))))).trans_eq (Q.norm_map _)

end PaperFormalization.Internal

end
