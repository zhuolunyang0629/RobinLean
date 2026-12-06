module

public import PaperFormalization.Internal.Section3MeanControlMain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # Section 8 mean control (variable bonding): abstract face estimate

Weighted variant of `section3MC_face_core`: the integrand is an abstract function `P` supported in
the ball `B(ξ, r)` and pointwise controlled by the face-trace oscillations.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- Abstract weighted face estimate: an integrand `P` supported in `B(ξ,r)` with
`|P t| ≤ k (|tr₀ t - m| + |tr₁ t - m|) + C₀` is controlled by the fibre oscillation integral and the
vertical derivative. -/
theorem section8MC_face_core {d : ℕ} {ε R r κ₂ S m k C₀ : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hk : 0 ≤ k) (hC₀ : 0 ≤ C₀) (hS0 : 0 ≤ S) (hκ₂ : 0 ≤ κ₂) {ξ : E d} (hball : Metric.ball ξ r ⊆ Metric.ball 0 R)
    (tr : Fin 2 → E d → ℝ) (U : E d × ℝ → ℝ) (δ Vt P : E d → ℝ)
    (hP : ∀ t ∈ Metric.ball ξ r, |P t| ≤ k * (|tr 0 t - m| + |tr 1 t - m|) + C₀)
    (hP0 : ∀ t, t ∉ Metric.ball ξ r → P t = 0)
    (hthick : ∀ t ∈ Metric.ball ξ r, δ t ≤ κ₂ * r ^ 2)
    (htrace : ∀ᵐ t ∂volume.restrict (Metric.ball (0 : E d) R),
      IntegrableOn (fun z => U (t, z)) (Ioo (-ε) ε) ∧
      ∀ i : Fin 2, |tr i t - (2 * ε)⁻¹ * ∫ z in Ioo (-ε) ε, U (t, z)| ≤ Vt t)
    (hvert : ∀ᵐ t ∂volume.restrict (Metric.ball (0 : E d) R), t ∈ Metric.ball ξ r →
      Vt t ≤ δ t * S)
    (hUm : AEMeasurable (fun p => ENNReal.ofReal |U p - m|)
      ((volume.restrict (Metric.ball ξ r)).prod (volume.restrict (Ioo (-ε) ε)))) :
    ENNReal.ofReal |∫ t in Metric.ball 0 R, P t| ≤
      ENNReal.ofReal (k / ε) *
        ∫⁻ p, ENNReal.ofReal |U p - m| ∂((volume.restrict (Metric.ball ξ r)).prod
            (volume.restrict (Ioo (-ε) ε))) +
      ENNReal.ofReal ((2 * k * κ₂ * r ^ 2 * S + C₀) * (volume (Metric.ball ξ r)).toReal) := by
  set B := Metric.ball ξ r with hB
  set I := Ioo (-ε) ε with hI
  have hk0 : 0 ≤ k / ε := by positivity
  set C₁ := 2 * k * κ₂ * r ^ 2 * S + C₀ with hC₁
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hpt : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : E d) R)),
      ENNReal.ofReal |P t| ≤
      B.indicator (fun t => ENNReal.ofReal C₁ + ENNReal.ofReal (k / ε) *
        ENNReal.ofReal (∫ z in I, |U (t, z) - m|)) t := by
    filter_upwards [htrace, hvert] with t ht hvt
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
      have hpw := hP t htB
      rw [← ENNReal.ofReal_mul hk0]
      refine le_trans ?_ ENNReal.ofReal_add_le
      apply ENNReal.ofReal_le_ofReal
      calc _ ≤ k * (|tr 0 t - m| + |tr 1 t - m|) + C₀ := hpw
        _ ≤ k * ((κ₂ * r ^ 2 * S + (2 * ε)⁻¹ * Iu) +
              (κ₂ * r ^ 2 * S + (2 * ε)⁻¹ * Iu)) + C₀ := by
          gcongr
          · exact htri 0
          · exact htri 1
        _ = C₁ + k / ε * Iu := by
          rw [hC₁]
          field_simp
          try ring
    · rw [Set.indicator_of_notMem htB, hP0 t htB]
      simp
  have hIu : ∀ᵐ t ∂(volume.restrict B), ENNReal.ofReal (∫ z in I, |U (t, z) - m|) =
      ∫⁻ z in I, ENNReal.ofReal |U (t, z) - m| := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hball htrace] with t ht
    exact ofReal_integral_eq_lintegral_ofReal ((ht.1.sub (integrableOn_const
      (by simp [hI, Real.volume_Ioo]))).abs)
      (Filter.Eventually.of_forall fun z => abs_nonneg _)
  calc _ ≤ ∫⁻ t, ENNReal.ofReal |P t| ∂(volume.restrict (Metric.ball (0 : E d) R)) := by
        rw [← Real.enorm_eq_ofReal_abs]
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        simp only [Real.enorm_eq_ofReal_abs]
    _ ≤ ∫⁻ t, B.indicator (fun t => ENNReal.ofReal C₁ + ENNReal.ofReal (k / ε) *
          ENNReal.ofReal (∫ z in I, |U (t, z) - m|)) t
          ∂(volume.restrict (Metric.ball (0 : E d) R)) :=
        lintegral_mono_ae hpt
    _ = ∫⁻ t in B, (ENNReal.ofReal C₁ + ENNReal.ofReal (k / ε) *
          ENNReal.ofReal (∫ z in I, |U (t, z) - m|)) := by
        rw [lintegral_indicator Metric.isOpen_ball.measurableSet,
          Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
          Set.inter_eq_left.mpr hball]
    _ = ENNReal.ofReal C₁ * volume B + ENNReal.ofReal (k / ε) *
          ∫⁻ t in B, ENNReal.ofReal (∫ z in I, |U (t, z) - m|) := by
        rw [lintegral_add_left' aemeasurable_const, lintegral_const, Measure.restrict_apply_univ,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = _ := by
        rw [lintegral_congr_ae hIu, ← lintegral_prod _ hUm, add_comm,
          ENNReal.ofReal_mul hC₁0, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

end PaperFormalization.Internal

end
