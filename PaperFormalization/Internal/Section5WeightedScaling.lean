module

public import PaperFormalization.Frozen.Section5WeightedNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Exact rescaling of the Section 5 weighted norm

The dilation transports restricted volume up to a nonzero constant. The measurable
embedding form of the eLpNorm change of variables also covers nonmeasurable functions.
The final equality preserves both forcing terms and every real weight exponent.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))

/-- The full eLpNorm at infinity is unchanged by dilation of a punctured ball. -/
theorem section5_weighted_scaling_norm_comp (d : ℕ) (R : ℝ) (hR : 0 < R)
    (f : E d → ℝ) :
    eLpNorm (fun t => f (R • t)) ∞ (volume.restrict (Metric.ball 0 1 \ {0})) =
      eLpNorm f ∞ (volume.restrict (Metric.ball 0 R \ {0})) := by
  let e : E d ≃ᵐ E d :=
    (Homeomorph.smul (isUnit_iff_ne_zero.2 hR.ne').unit).toMeasurableEquiv
  have he : (e : E d → E d) = (fun t => R • t) := rfl
  have hpre : e ⁻¹' (Metric.ball 0 R \ {0}) = Metric.ball 0 1 \ {0} := by
    ext t
    simp only [Set.mem_preimage, he, Set.mem_sdiff, Metric.mem_ball, dist_zero_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hR, Set.mem_singleton_iff,
      smul_eq_zero, hR.ne', false_or]
    constructor
    · rintro ⟨h, hn⟩
      exact ⟨(mul_lt_iff_lt_one_right hR).mp h, hn⟩
    · rintro ⟨h, hn⟩
      exact ⟨(mul_lt_iff_lt_one_right hR).mpr h, hn⟩
  have hmap : Measure.map e (volume.restrict (Metric.ball 0 1 \ {0})) =
      ENNReal.ofReal (abs (R ^ Module.finrank ℝ (E d))⁻¹) •
        volume.restrict (Metric.ball 0 R \ {0}) := by
    rw [← hpre, ← e.restrict_map, he, Measure.map_addHaar_smul volume hR.ne',
      Measure.restrict_smul]
  have hc : ENNReal.ofReal (abs (R ^ Module.finrank ℝ (E d))⁻¹) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hR.ne'))))
  have hn := e.measurableEmbedding.eLpNorm_map_measure (g := f) (p := ∞)
    (μ := volume.restrict (Metric.ball 0 1 \ {0}))
  rw [hmap, eLpNorm_smul_measure_of_ne_zero hc] at hn
  simpa only [he, one_div, ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero,
    one_smul, Function.comp_def] using hn.symm

/-- Exact factorization of the denominator under a positive dilation. -/
theorem section5_weighted_scaling_weight (d : ℕ) (R ε σ s : ℝ) (hR : 0 < R)
    (hε : 0 < ε) (t : E d) :
    ‖R • t‖ ^ σ * (ε + ‖R • t‖ ^ 2) ^ (1 - s) =
      R ^ (σ + 2 * (1 - s)) *
        (‖t‖ ^ σ * (ε / R ^ 2 + ‖t‖ ^ 2) ^ (1 - s)) := by
  have he : ε + (R * ‖t‖) ^ 2 = R ^ 2 * (ε / R ^ 2 + ‖t‖ ^ 2) := by
    field_simp [hR.ne']
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, he,
    Real.mul_rpow hR.le (norm_nonneg t),
    Real.mul_rpow (sq_nonneg R) (by positivity),
    ← Real.rpow_natCast_mul hR.le, Real.rpow_add hR]
  ring

/-- Pointwise rescaling of the norm quotient, including a scalar amplitude. -/
theorem section5_weighted_scaling_quotient (d : ℕ) (V : Type*) [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (R ε σ s a : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (f : E d → V) (t : E d) :
    ‖a • f (R • t)‖ / (‖t‖ ^ σ * (ε / R ^ 2 + ‖t‖ ^ 2) ^ (1 - s)) =
      (|a| * R ^ (σ + 2 * (1 - s))) *
        (‖f (R • t)‖ / (‖R • t‖ ^ σ * (ε + ‖R • t‖ ^ 2) ^ (1 - s))) := by
  rw [section5_weighted_scaling_weight d R ε σ s hR hε, norm_smul, Real.norm_eq_abs]
  have hc : R ^ (σ + 2 * (1 - s)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hR _)
  calc
    |a| * ‖f (R • t)‖ / (‖t‖ ^ σ * (ε / R ^ 2 + ‖t‖ ^ 2) ^ (1 - s)) =
        |a| * (‖f (R • t)‖ / (‖t‖ ^ σ * (ε / R ^ 2 + ‖t‖ ^ 2) ^ (1 - s))) := by ring
    _ = |a| * ((R ^ (σ + 2 * (1 - s)) * ‖f (R • t)‖) /
        (R ^ (σ + 2 * (1 - s)) *
          (‖t‖ ^ σ * (ε / R ^ 2 + ‖t‖ ^ 2) ^ (1 - s)))) := by
      rw [mul_div_mul_left _ _ hc]
    _ = _ := by ring

/-- Weighted scaling for a real normed space codomain and any scalar amplitude. -/
theorem section5_weighted_scaling_general (d : ℕ) (V : Type*) [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (R ε σ s a : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (hεR : 0 < ε / R ^ 2) (f : E d → V) :
    section5WeightedNorm (ε / R ^ 2) hεR σ s (Metric.ball 0 1)
        (fun t => a • f (R • t)) =
      ENNReal.ofReal (|a| * R ^ (σ + 2 * (1 - s))) *
        section5WeightedNorm ε hε σ s (Metric.ball 0 R) f := by
  unfold section5WeightedNorm
  simp_rw [section5_weighted_scaling_quotient d V R ε σ s a hR hε]
  change eLpNorm ((|a| * R ^ (σ + 2 * (1 - s))) •
    (fun t => (‖f (R • t)‖ / (‖R • t‖ ^ σ * (ε + ‖R • t‖ ^ 2) ^ (1 - s)))) ) ∞ _ = _
  rw [eLpNorm_const_smul, section5_weighted_scaling_norm_comp d R hR
    (fun t => ‖f t‖ / (‖t‖ ^ σ * (ε + ‖t‖ ^ 2) ^ (1 - s)))]
  rw [Real.enorm_eq_ofReal (by positivity)]

/-- The exact common rescaling factor for the vector and scalar forcing terms. -/
theorem section5_weighted_rescale (d : ℕ) (R ε : ℝ)
    (hR : 0 < R) (hε : 0 < ε) (hεR : 0 < ε / R ^ 2) (σ s : ℝ)
    (F : E d → E d) (G : E d → ℝ) :
  section5WeightedNorm (ε / R ^ 2) hεR σ s (Metric.ball 0 1)
      (fun t => R⁻¹ • F (R • t)) =
    ENNReal.ofReal (R ^ (1 + σ - 2 * s)) *
      section5WeightedNorm ε hε σ s (Metric.ball 0 R) F ∧
  section5WeightedNorm (ε / R ^ 2) hεR (σ - 1) s (Metric.ball 0 1)
      (fun t => G (R • t)) =
    ENNReal.ofReal (R ^ (1 + σ - 2 * s)) *
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 R) G := by
  constructor
  · rw [section5_weighted_scaling_general d (E d) R ε σ s R⁻¹ hR hε hεR F]
    congr 2
    rw [abs_of_pos (inv_pos.mpr hR), ← Real.rpow_neg_one R,
      ← Real.rpow_add hR]
    congr 1
    ring
  · have hg := section5_weighted_scaling_general d ℝ R ε (σ - 1) s 1 hR hε hεR G
    simp only [one_smul, abs_one, one_mul] at hg
    rw [hg]
    congr 2
    congr 1
    ring

end PaperFormalization.Internal

end
