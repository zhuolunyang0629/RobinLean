module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Change of variables under the dilation `t ↦ R • t`

For `R > 0` the dilation maps restricted volume on `(R • ·)⁻¹' T` to `R⁻ᵈ` times restricted
volume on `T`. This transports a.e. equalities, `eLpNorm`s (exactly; the essential supremum is
unchanged), `MemLp`, integrability and integrals; `(R • ·)⁻¹' B_R = B_1`.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))

/-- The dilation by `R` pulls `B_R` back to `B_1`. -/
theorem section5_dilation_preimage_ball (d : ℕ) (R : ℝ) (hR : 0 < R) :
    (fun t : E d => R • t) ⁻¹' Metric.ball 0 R = Metric.ball 0 1 := by
  ext t
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos hR]
  exact mul_lt_iff_lt_one_right hR

theorem section5_dilation_measurableEmbedding (d : ℕ) (R : ℝ) (hR : 0 < R) :
    MeasurableEmbedding (fun t : E d => R • t) :=
  (Homeomorph.smul (isUnit_iff_ne_zero.2 hR.ne').unit).toMeasurableEquiv.measurableEmbedding

/-- Push-forward of restricted volume under the dilation. -/
theorem section5_dilation_map_restrict (d : ℕ) (R : ℝ) (hR : 0 < R) (T : Set (E d)) :
    Measure.map (fun t : E d => R • t) (volume.restrict ((fun t : E d => R • t) ⁻¹' T)) =
      ENNReal.ofReal ((R ^ d)⁻¹) • volume.restrict T := by
  rw [← (section5_dilation_measurableEmbedding d R hR).restrict_map,
    Measure.map_addHaar_smul volume hR.ne', Measure.restrict_smul, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hR d))]

theorem section5_dilation_const_ne_zero (d : ℕ) (R : ℝ) (hR : 0 < R) :
    ENNReal.ofReal ((R ^ d)⁻¹) ≠ 0 :=
  ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hR d)))

/-- Exact scaling of every `eLpNorm` (no measurability needed). -/
theorem section5_dilation_eLpNorm (d : ℕ) (R : ℝ) (hR : 0 < R) (T : Set (E d))
    {V : Type*} [NormedAddCommGroup V] (f : E d → V) (p : ℝ≥0∞) :
    eLpNorm (fun t => f (R • t)) p (volume.restrict ((fun t : E d => R • t) ⁻¹' T)) =
      ENNReal.ofReal ((R ^ d)⁻¹) ^ (1 / p).toReal * eLpNorm f p (volume.restrict T) := by
  have hn := (section5_dilation_measurableEmbedding d R hR).eLpNorm_map_measure (g := f) (p := p)
    (μ := volume.restrict ((fun t : E d => R • t) ⁻¹' T))
  rw [section5_dilation_map_restrict d R hR T,
    eLpNorm_smul_measure_of_ne_zero (section5_dilation_const_ne_zero d R hR)] at hn
  exact hn.symm

/-- The essential supremum is invariant under the dilation. -/
theorem section5_dilation_eLpNorm_top (d : ℕ) (R : ℝ) (hR : 0 < R) (T : Set (E d))
    {V : Type*} [NormedAddCommGroup V] (f : E d → V) :
    eLpNorm (fun t => f (R • t)) ∞ (volume.restrict ((fun t : E d => R • t) ⁻¹' T)) =
      eLpNorm f ∞ (volume.restrict T) := by
  rw [section5_dilation_eLpNorm d R hR T f ∞]
  simp

theorem section5_dilation_memLp (d : ℕ) (R : ℝ) (hR : 0 < R) (T : Set (E d))
    {V : Type*} [NormedAddCommGroup V] {f : E d → V} {p : ℝ≥0∞}
    (hf : MemLp f p (volume.restrict T)) :
    MemLp (fun t => f (R • t)) p (volume.restrict ((fun t : E d => R • t) ⁻¹' T)) := by
  rw [memLp_iff, section5_dilation_eLpNorm d R hR T f p]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
    ENNReal.ofReal_ne_top) (memLp_iff.mp hf)

theorem section5_dilation_integrable (d : ℕ) (R : ℝ) (hR : 0 < R) (T : Set (E d))
    {V : Type*} [NormedAddCommGroup V] {f : E d → V}
    (hf : Integrable f (volume.restrict T)) :
    Integrable (fun t => f (R • t)) (volume.restrict ((fun t : E d => R • t) ⁻¹' T)) := by
  rw [← memLp_one_iff_integrable] at hf ⊢
  exact section5_dilation_memLp d R hR T hf

theorem section5_dilation_integral (d : ℕ) (R : ℝ) (hR : 0 < R) (T : Set (E d))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : E d → V) :
    ∫ t, f (R • t) ∂(volume.restrict ((fun t : E d => R • t) ⁻¹' T)) =
      (R ^ d)⁻¹ • ∫ t, f t ∂(volume.restrict T) := by
  rw [← (section5_dilation_measurableEmbedding d R hR).integral_map,
    section5_dilation_map_restrict d R hR T, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr (pow_pos hR d)).le]

theorem section5_dilation_ae_eq (d : ℕ) (R : ℝ) (hR : 0 < R) (T : Set (E d))
    {V : Type*} {f g : E d → V} (hfg : f =ᵐ[volume.restrict T] g) :
    (fun t => f (R • t)) =ᵐ[volume.restrict ((fun t : E d => R • t) ⁻¹' T)]
      (fun t => g (R • t)) := by
  have h : ∀ᵐ x ∂(Measure.map (fun t : E d => R • t)
      (volume.restrict ((fun t : E d => R • t) ⁻¹' T))), f x = g x := by
    rw [section5_dilation_map_restrict d R hR T]
    exact Measure.ae_smul_measure hfg _
  exact ((section5_dilation_measurableEmbedding d R hR).ae_map_iff).mp h

/-! ### The ball versions `B_R → B_1` -/

theorem section5_dilation_memLp_ball (d : ℕ) (R : ℝ) (hR : 0 < R)
    {V : Type*} [NormedAddCommGroup V] {f : E d → V} {p : ℝ≥0∞}
    (hf : MemLp f p (volume.restrict (Metric.ball (0 : E d) R))) :
    MemLp (fun t => f (R • t)) p (volume.restrict (Metric.ball (0 : E d) 1)) := by
  have h := section5_dilation_memLp d R hR (Metric.ball 0 R) hf
  rwa [section5_dilation_preimage_ball d R hR] at h

theorem section5_dilation_ae_eq_ball (d : ℕ) (R : ℝ) (hR : 0 < R)
    {V : Type*} {f g : E d → V} (hfg : f =ᵐ[volume.restrict (Metric.ball (0 : E d) R)] g) :
    (fun t => f (R • t)) =ᵐ[volume.restrict (Metric.ball (0 : E d) 1)] (fun t => g (R • t)) := by
  have h := section5_dilation_ae_eq d R hR (Metric.ball 0 R) hfg
  rwa [section5_dilation_preimage_ball d R hR] at h

theorem section5_dilation_integrable_ball (d : ℕ) (R : ℝ) (hR : 0 < R)
    {V : Type*} [NormedAddCommGroup V] {f : E d → V}
    (hf : Integrable f (volume.restrict (Metric.ball (0 : E d) R))) :
    Integrable (fun t => f (R • t)) (volume.restrict (Metric.ball (0 : E d) 1)) := by
  have h := section5_dilation_integrable d R hR (Metric.ball 0 R) hf
  rwa [section5_dilation_preimage_ball d R hR] at h

theorem section5_dilation_integral_ball (d : ℕ) (R : ℝ) (hR : 0 < R)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : E d → V) :
    ∫ t, f (R • t) ∂(volume.restrict (Metric.ball (0 : E d) 1)) =
      (R ^ d)⁻¹ • ∫ t, f t ∂(volume.restrict (Metric.ball (0 : E d) R)) := by
  have h := section5_dilation_integral d R hR (Metric.ball 0 R) f
  rwa [section5_dilation_preimage_ball d R hR] at h

theorem section5_dilation_eLpNorm_top_ball (d : ℕ) (R : ℝ) (hR : 0 < R)
    {V : Type*} [NormedAddCommGroup V] (f : E d → V) :
    eLpNorm (fun t => f (R • t)) ∞ (volume.restrict (Metric.ball (0 : E d) 1)) =
      eLpNorm f ∞ (volume.restrict (Metric.ball (0 : E d) R)) := by
  have h := section5_dilation_eLpNorm_top d R hR (Metric.ball 0 R) f
  rwa [section5_dilation_preimage_ball d R hR] at h

end PaperFormalization.Internal

end
