module

public import PaperFormalization.Internal.Section3MeanControlFaceAux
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

/-! # Section 3 mean control: the face estimate

Part of the proof of `section3_mean_control`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- Abstract face estimate: the Robin face terms minus `(m - m₀) ∫ φ (s₀ + s₁)` are controlled by
fibre oscillations, the vertical derivative, the datum jump and the datum oscillation. -/
theorem section3MC_face_core {d : ℕ} {ε R c₂ r κ₂ S m Gr : ℝ} (hε : 0 < ε) (hc₂ : 0 < c₂)
    (hr : 0 < r) (hS0 : 0 ≤ S) (hκ₂ : 0 ≤ κ₂) (hGr : 0 ≤ Gr) {ξ : E d}
    (hball : Metric.ball ξ r ⊆ Metric.ball 0 R)
    (tr g D : Fin 2 → E d → ℝ) (U : E d × ℝ → ℝ) (δ Vt φ : E d → ℝ)
    (hφcont : Continuous φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Metric.ball ξ r)
    (hφ01 : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1)
    (hDc : ∀ i, ContinuousOn (D i) (Metric.ball 0 R))
    (hD : ∀ i, ∀ t ∈ Metric.ball (0 : E d) R, 0 ≤ D i t ∧ D i t ≤ c₂)
    (hDr : ∀ i, ∀ t ∈ Metric.ball ξ r, D i t ≤ c₂ * (5 * r))
    (hgc : ∀ i, ContinuousOn (g i) (Metric.ball 0 R))
    (htrI : ∀ i, Integrable (tr i) (volume.restrict (Metric.ball 0 R)))
    (hG : ∀ t ∈ Metric.ball ξ r, |g 0 0 - g 0 t| + |g 1 0 - g 1 t| ≤ Gr)
    (hthick : ∀ t ∈ Metric.ball ξ r, δ t ≤ κ₂ * r ^ 2)
    (htrace : ∀ᵐ t ∂volume.restrict (Metric.ball (0 : E d) R),
      IntegrableOn (fun z => U (t, z)) (Ioo (-ε) ε) ∧
      ∀ i : Fin 2, |tr i t - (2 * ε)⁻¹ * ∫ z in Ioo (-ε) ε, U (t, z)| ≤ Vt t)
    (hvert : ∀ᵐ t ∂volume.restrict (Metric.ball (0 : E d) R), t ∈ Metric.ball ξ r →
      Vt t ≤ δ t * S)
    (hUm : AEMeasurable (fun p => ENNReal.ofReal |U p - m|)
      ((volume.restrict (Metric.ball ξ r)).prod (volume.restrict (Ioo (-ε) ε)))) :
    ENNReal.ofReal |(∑ i : Fin 2, ∫ t in Metric.ball 0 R,
        (tr i t - g i t) * φ t * Real.sqrt (1 + D i t ^ 2)) -
      (m - (g 0 0 + g 1 0) / 2) * ∫ t in Metric.ball 0 R,
        φ t * (Real.sqrt (1 + D 0 t ^ 2) + Real.sqrt (1 + D 1 t ^ 2))| ≤
      ENNReal.ofReal ((1 + c₂) / ε) *
        ∫⁻ p, ENNReal.ofReal |U p - m| ∂((volume.restrict (Metric.ball ξ r)).prod
            (volume.restrict (Ioo (-ε) ε))) +
      ENNReal.ofReal ((2 * (1 + c₂) * κ₂ * r ^ 2 * S + 5 * c₂ * r * |g 0 0 - g 1 0| +
        (1 + c₂) * Gr) * (volume (Metric.ball ξ r)).toReal) := by
  set B := Metric.ball ξ r with hB
  set I := Ioo (-ε) ε with hI
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E d) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hsc (i : Fin 2) : ContinuousOn (fun t => Real.sqrt (1 + D i t ^ 2)) (Metric.ball 0 R) :=
    (continuousOn_const.add ((hDc i).pow 2)).sqrt
  have hsb (i : Fin 2) (t : E d) (ht : t ∈ Metric.ball 0 R) :
      1 ≤ Real.sqrt (1 + D i t ^ 2) ∧ Real.sqrt (1 + D i t ^ 2) ≤ 1 + c₂ := by
    obtain ⟨l, u'⟩ := section3MC_sqrt_bounds (hD i t ht).1
    exact ⟨l, u'.trans (by linarith [(hD i t ht).2])⟩
  have hφU : tsupport φ ⊆ Metric.ball 0 R := hφs.trans hball
  have hφsI (i : Fin 2) : Integrable (fun t => φ t * Real.sqrt (1 + D i t ^ 2))
      (volume.restrict (Metric.ball (0 : E d) R)) :=
    (section3MC_integrable_mul_of_tsupport Metric.isOpen_ball hφcont hφc hφU (hsc i)).restrict
  have hgsI (i : Fin 2) : Integrable (fun t => φ t * (g i t * Real.sqrt (1 + D i t ^ 2)))
      (volume.restrict (Metric.ball (0 : E d) R)) :=
    (section3MC_integrable_mul_of_tsupport Metric.isOpen_ball hφcont hφc hφU
      ((hgc i).mul (hsc i))).restrict
  have htrsI (i : Fin 2) :
      Integrable (fun t => tr i t * (φ t * Real.sqrt (1 + D i t ^ 2)))
        (volume.restrict (Metric.ball (0 : E d) R)) := by
    refine (htrI i).mul_bdd (hφsI i).aestronglyMeasurable (c := 1 + c₂) ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ01 t).1,
      abs_of_nonneg (by linarith [(hsb i t ht).1])]
    calc φ t * Real.sqrt (1 + D i t ^ 2) ≤ 1 * (1 + c₂) :=
          mul_le_mul (hφ01 t).2 (hsb i t ht).2 (by linarith [(hsb i t ht).1]) zero_le_one
      _ = 1 + c₂ := one_mul _
  have hFI (i : Fin 2) :
      Integrable (fun t => (tr i t - g i t) * φ t * Real.sqrt (1 + D i t ^ 2))
        (volume.restrict (Metric.ball (0 : E d) R)) := by
    refine ((htrsI i).sub (hgsI i)).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply]
    ring
  have hφs01 : Integrable (fun t => φ t * (Real.sqrt (1 + D 0 t ^ 2) +
      Real.sqrt (1 + D 1 t ^ 2))) (volume.restrict (Metric.ball (0 : E d) R)) :=
    ((hφsI 0).add (hφsI 1)).congr (Filter.Eventually.of_forall fun t => by
      simp only [Pi.add_apply]; ring)
  have hErI : (∑ i : Fin 2, ∫ t in Metric.ball 0 R,
        (tr i t - g i t) * φ t * Real.sqrt (1 + D i t ^ 2)) -
      (m - (g 0 0 + g 1 0) / 2) * ∫ t in Metric.ball 0 R,
        φ t * (Real.sqrt (1 + D 0 t ^ 2) + Real.sqrt (1 + D 1 t ^ 2)) =
      ∫ t, ((tr 0 t - g 0 t) * φ t * Real.sqrt (1 + D 0 t ^ 2) +
        (tr 1 t - g 1 t) * φ t * Real.sqrt (1 + D 1 t ^ 2) -
        (m - (g 0 0 + g 1 0) / 2) * (φ t * (Real.sqrt (1 + D 0 t ^ 2) +
          Real.sqrt (1 + D 1 t ^ 2)))) ∂(volume.restrict (Metric.ball (0 : E d) R)) := by
    have hA : Integrable (fun t => (tr 0 t - g 0 t) * φ t * Real.sqrt (1 + D 0 t ^ 2) +
        (tr 1 t - g 1 t) * φ t * Real.sqrt (1 + D 1 t ^ 2))
        (volume.restrict (Metric.ball (0 : E d) R)) := (hFI 0).add (hFI 1)
    have hC : Integrable (fun t => (m - (g 0 0 + g 1 0) / 2) * (φ t *
        (Real.sqrt (1 + D 0 t ^ 2) + Real.sqrt (1 + D 1 t ^ 2))))
        (volume.restrict (Metric.ball (0 : E d) R)) := hφs01.const_mul _
    rw [integral_sub hA hC, integral_add (hFI 0) (hFI 1), integral_const_mul, Fin.sum_univ_two]
  rw [hErI]
  set C₀ := 2 * (1 + c₂) * κ₂ * r ^ 2 * S + 5 * c₂ * r * |g 0 0 - g 1 0| + (1 + c₂) * Gr
    with hC₀
  have hC₀0 : 0 ≤ C₀ := by rw [hC₀]; positivity
  have hk0 : 0 ≤ (1 + c₂) / ε := by positivity
  have hpt : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : E d) R)),
      ENNReal.ofReal |(tr 0 t - g 0 t) * φ t * Real.sqrt (1 + D 0 t ^ 2) +
        (tr 1 t - g 1 t) * φ t * Real.sqrt (1 + D 1 t ^ 2) -
        (m - (g 0 0 + g 1 0) / 2) * (φ t * (Real.sqrt (1 + D 0 t ^ 2) +
          Real.sqrt (1 + D 1 t ^ 2)))| ≤
      B.indicator (fun t => ENNReal.ofReal C₀ + ENNReal.ofReal ((1 + c₂) / ε) *
        ENNReal.ofReal (∫ z in I, |U (t, z) - m|)) t := by
    filter_upwards [htrace, hvert, ae_restrict_mem Metric.isOpen_ball.measurableSet] with
      t ht hvt htR
    by_cases htB : t ∈ B
    · rw [Set.indicator_of_mem htB]
      obtain ⟨hUint, htr⟩ := ht
      set Ub := (2 * ε)⁻¹ * ∫ z in I, U (t, z) with hUb
      set Iu := ∫ z in I, |U (t, z) - m| with hIu
      have hI0 : 0 ≤ Iu := setIntegral_nonneg measurableSet_Ioo fun z _ => abs_nonneg _
      have hUm' : |Ub - m| ≤ (2 * ε)⁻¹ * Iu := by
        have hrw : Ub - m = (2 * ε)⁻¹ * ∫ z in I, (U (t, z) - m) := by
          rw [integral_sub hUint (integrableOn_const (by simp [hI, Real.volume_Ioo])),
            setIntegral_const, measureReal_def, hI, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul, hUb]
          field_simp
          try ring
        rw [hrw, abs_mul, abs_of_pos (inv_pos.mpr (by linarith))]
        gcongr
        exact abs_integral_le_integral_abs
      have hδ := hthick t htB
      have hvt' := hvt htB
      have htri (i : Fin 2) : |tr i t - m| ≤ κ₂ * r ^ 2 * S + (2 * ε)⁻¹ * Iu := by
        calc |tr i t - m| ≤ |tr i t - Ub| + |Ub - m| := abs_sub_le _ _ _
          _ ≤ δ t * S + (2 * ε)⁻¹ * Iu := add_le_add ((htr i).trans hvt') hUm'
          _ ≤ _ := by gcongr
      have hpw := section3MC_face_pointwise (tr0 := tr 0 t) (tr1 := tr 1 t) (m := m)
        (hφ01 t).1 (hφ01 t).2 hc₂.le (hD 0 t htR).1 (hD 1 t htR).1 (hDr 0 t htB) (hDr 1 t htB)
        rfl rfl (hD 0 t htR).2 (hD 1 t htR).2 (hG t htB)
      rw [← ENNReal.ofReal_mul hk0]
      refine le_trans ?_ ENNReal.ofReal_add_le
      apply ENNReal.ofReal_le_ofReal
      calc _ ≤ (1 + c₂) * (|tr 0 t - m| + |tr 1 t - m|) + c₂ * (5 * r) * |g 0 0 - g 1 0| +
            (1 + c₂) * Gr := hpw
        _ ≤ (1 + c₂) * ((κ₂ * r ^ 2 * S + (2 * ε)⁻¹ * Iu) +
              (κ₂ * r ^ 2 * S + (2 * ε)⁻¹ * Iu)) + c₂ * (5 * r) * |g 0 0 - g 1 0| +
            (1 + c₂) * Gr := by
          gcongr
          · exact htri 0
          · exact htri 1
        _ = C₀ + (1 + c₂) / ε * Iu := by
          rw [hC₀]
          field_simp
          try ring
    · rw [Set.indicator_of_notMem htB]
      have hφ0 : φ t = 0 := image_eq_zero_of_notMem_tsupport (fun h' => htB (hφs h'))
      simp [hφ0]
  have hIu : ∀ᵐ t ∂(volume.restrict B), ENNReal.ofReal (∫ z in I, |U (t, z) - m|) =
      ∫⁻ z in I, ENNReal.ofReal |U (t, z) - m| := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hball htrace] with t ht
    exact ofReal_integral_eq_lintegral_ofReal ((ht.1.sub (integrableOn_const
      (by simp [hI, Real.volume_Ioo]))).abs)
      (Filter.Eventually.of_forall fun z => abs_nonneg _)
  calc _ ≤ ∫⁻ t, ENNReal.ofReal |(tr 0 t - g 0 t) * φ t * Real.sqrt (1 + D 0 t ^ 2) +
        (tr 1 t - g 1 t) * φ t * Real.sqrt (1 + D 1 t ^ 2) -
        (m - (g 0 0 + g 1 0) / 2) * (φ t * (Real.sqrt (1 + D 0 t ^ 2) +
          Real.sqrt (1 + D 1 t ^ 2)))| ∂(volume.restrict (Metric.ball (0 : E d) R)) := by
        rw [← Real.enorm_eq_ofReal_abs]
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        simp only [Real.enorm_eq_ofReal_abs]
    _ ≤ ∫⁻ t, B.indicator (fun t => ENNReal.ofReal C₀ + ENNReal.ofReal ((1 + c₂) / ε) *
          ENNReal.ofReal (∫ z in I, |U (t, z) - m|)) t
          ∂(volume.restrict (Metric.ball (0 : E d) R)) :=
        lintegral_mono_ae hpt
    _ = ∫⁻ t in B, (ENNReal.ofReal C₀ + ENNReal.ofReal ((1 + c₂) / ε) *
          ENNReal.ofReal (∫ z in I, |U (t, z) - m|)) := by
        rw [lintegral_indicator Metric.isOpen_ball.measurableSet,
          Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
          Set.inter_eq_left.mpr hball]
    _ = ENNReal.ofReal C₀ * volume B + ENNReal.ofReal ((1 + c₂) / ε) *
          ∫⁻ t in B, ENNReal.ofReal (∫ z in I, |U (t, z) - m|) := by
        rw [lintegral_add_left' aemeasurable_const, lintegral_const, Measure.restrict_apply_univ,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = _ := by
        rw [lintegral_congr_ae hIu, ← lintegral_prod _ hUm, add_comm,
          ENNReal.ofReal_mul hC₀0, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

end PaperFormalization.Internal
