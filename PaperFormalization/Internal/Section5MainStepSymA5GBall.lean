module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Internal.Section5SphereScaling
public import PaperFormalization.Internal.Section5SphereCone
public import PaperFormalization.Internal.Section5SphereBallPolar
public import PaperFormalization.Internal.Section5SphereBall
public import Mathlib.Tactic.NormNum

/-! # Theorems 1.1/1.5: ball `L²` norm from a uniform spherical bound

`section5_sphere_to_ball` with a constant spherical bound `C` (any `C ≠ ∞`) in place of the
profile `A (ε + r²)^{β/2}`: if every spherical `L²` norm on radii `r < R` is at most `C`, then the
ball `L²` norm is at most `C |B_R|^{1/2}`. Same proof (polar integration, `section5_lintegral_ball_le`). -/

set_option autoImplicit false

public section

open MeasureTheory Metric Set Filter
open scoped NNReal ENNReal Pointwise

namespace PaperFormalization.Internal

/-- `section5_sphere_to_ball` with a uniform spherical bound. -/
theorem section5_stepsym_sphere_to_ball_le (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hvcont : ContinuousOn v (ball 0 R))
    (hv : MemLp v 2 (volume.restrict (ball 0 R)))
    (hs : ∀ (r : ℝ) (hr : 0 < r), r < R →
      eLpNorm v 2 (PaperFormalization.Section5.section5SphereProbability d hd r hr) ≤ C) :
    eLpNorm v 2 (volume.restrict (ball 0 R)) ≤
      C * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)) ^ (1 / 2 : ℝ) := by
  classical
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
    have hb : eLpNorm v 2
        (PaperFormalization.Section5.section5SphereProbability d hd r hr) ≤ C := hs r hr hrR
    have hm : AEStronglyMeasurable v
        (PaperFormalization.Section5.section5SphereProbability d hd r hr) :=
      aestronglyMeasurable_of_eLpNorm_ne_top (lt_of_le_of_lt hb hC.lt_top).ne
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
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC) hangular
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
      norm_num

end PaperFormalization.Internal

end
