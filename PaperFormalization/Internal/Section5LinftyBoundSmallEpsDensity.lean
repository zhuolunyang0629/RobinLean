module

public import PaperFormalization.Internal.Section5LinftyBoundData
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! # I01 Density -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- A positive density can be moved into the function in every finite positive
Lp norm. This keeps weighted forcing estimates on the ordinary radial APIs. -/
theorem section5_linfty_i01_eLpNorm_withDensity
    {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : Measure α) (a : α → ℝ) (ha : Measurable a) (hapos : ∀ x, 0 < a x)
    (p : ℝ) (hp : 0 < p) (f : α → V) (hf : AEStronglyMeasurable f m) :
    eLpNorm f (ENNReal.ofReal p) (m.withDensity (fun x => ENNReal.ofReal (a x))) =
      eLpNorm (fun x => a x ^ (1 / p) • f x) (ENNReal.ofReal p) m := by
  have hfν := hf.mono_ac (withDensity_absolutelyContinuous m
    (fun x => ENNReal.ofReal (a x)))
  have hpow : AEStronglyMeasurable (fun x => a x ^ (1 / p)) m :=
    (ha.pow_const _).aestronglyMeasurable
  have hprod : AEStronglyMeasurable (fun x => a x ^ (1 / p) • f x) m := hpow.smul hf
  rw [eLpNorm_eq_eLpNorm' (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top hfν,
    eLpNorm_eq_eLpNorm' (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top hprod]
  simp only [eLpNorm'_eq_lintegral_enorm, ENNReal.toReal_ofReal hp.le]
  congr 1
  rw [lintegral_withDensity_eq_lintegral_mul₀
    (ha.ennreal_ofReal.aemeasurable) (hf.enorm.pow_const p)]
  apply lintegral_congr
  intro x
  rw [enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    Real.enorm_of_nonneg (Real.rpow_nonneg (hapos x).le _),
    ← ENNReal.ofReal_rpow_of_pos (hapos x), ← ENNReal.rpow_mul]
  have hexp : (1 / p) * p = 1 := by field_simp
  rw [hexp, ENNReal.rpow_one]
  simp only [Pi.mul_apply]

/-- On the small-epsilon unit ball the diffusion measure is at most twice
ordinary volume. This bound is independent of epsilon. -/
theorem section5_linfty_i01_measure_le
    (d : ℕ) (ε : ℝ) (_hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (volume.restrict (Metric.ball (0 : E d) 1)).withDensity
      (fun x => ENNReal.ofReal (ε + ‖x‖ ^ 2)) ≤
        (2 : ℝ≥0∞) • volume.restrict (Metric.ball (0 : E d) 1) := by
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  have hx1 : ‖x‖ ≤ 1 := (show ‖x‖ < 1 by simpa using hx).le
  have hb : ε + ‖x‖ ^ 2 ≤ 2 := by nlinarith only [hε1, hx1, norm_nonneg x]
  simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hb

/-- Positive epsilon gives exactly the same a.e. propositions for weighted
and ordinary volume, including the origin. -/
theorem section5_linfty_i01_ae_iff
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) (P : E d → Prop) :
    (∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E d) 1)).withDensity
      (fun x => ENNReal.ofReal (ε + ‖x‖ ^ 2)), P x) ↔
        ∀ᵐ x ∂volume.restrict (Metric.ball 0 1), P x := by
  rw [ae_withDensity_iff (by fun_prop)]
  have hpos (x : E d) : ENNReal.ofReal (ε + ‖x‖ ^ 2) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (add_pos_of_pos_of_nonneg hε (sq_nonneg _)))
  constructor
  · intro h
    exact h.mono fun x hx => hx (hpos x)
  · intro h
    exact h.mono fun _ hx _ => hx

end PaperFormalization.Internal

end
