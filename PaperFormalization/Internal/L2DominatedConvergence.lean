module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum

/-!
# Dominated convergence in L²

An actual L² majorant gives finite L² norms for an almost everywhere strongly
measurable sequence. Almost everywhere pointwise convergence to zero then
implies convergence of its real L² seminorms to zero, for Euclidean volume in
every dimension and an arbitrary normed additive codomain.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace PaperFormalization.Internal

/-- An almost everywhere strongly measurable sequence dominated in norm by a
real L² function converges to zero in real L² seminorm whenever it converges
almost everywhere pointwise to zero. Each term's finite L² norm is derived
from the majorant before passing from extended nonnegative reals to reals. -/
theorem tendsto_eLpNorm_toReal_zero_of_dominated
    {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → EuclideanSpace ℝ (Fin d) → E}
    {B : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) volume)
    (hB : MemLp B 2 volume)
    (h_bound : ∀ n, ∀ᵐ x ∂volume, ‖f n x‖ ≤ B x)
    (h_lim : ∀ᵐ x ∂volume, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => (eLpNorm (f n) 2 volume).toReal) atTop (𝓝 0) := by
  have hf_memLp (n : ℕ) : MemLp (f n) 2 volume :=
    hB.mono' (hf n) (h_bound n)
  have hp_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hp_pos : 0 < (2 : ℝ≥0∞).toReal := ENNReal.toReal_pos hp_zero hp_top
  have hp_inv_pos : 0 < 1 / (2 : ℝ≥0∞).toReal := div_pos zero_lt_one hp_pos
  have hB_fin : (∫⁻ x, ‖B x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume) ≠ ∞ :=
    (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      hp_zero hp_top hB.eLpNorm_lt_top).ne
  have h_pow_meas (n : ℕ) :
      AEMeasurable (fun x => ‖f n x‖ₑ ^ (2 : ℝ≥0∞).toReal) volume :=
    (hf n).enorm.pow_const _
  have h_pow_bound (n : ℕ) :
      (fun x => ‖f n x‖ₑ ^ (2 : ℝ≥0∞).toReal) ≤ᵐ[volume]
        (fun x => ‖B x‖ₑ ^ (2 : ℝ≥0∞).toReal) := by
    filter_upwards [h_bound n] with x hx
    apply ENNReal.rpow_le_rpow _ hp_pos.le
    exact enorm_le_iff_norm_le.mpr (hx.trans (le_abs_self (B x)))
  have h_pow_lim : ∀ᵐ x ∂volume,
      Tendsto (fun n => ‖f n x‖ₑ ^ (2 : ℝ≥0∞).toReal) atTop (𝓝 0) := by
    filter_upwards [h_lim] with x hx
    simpa only [enorm_zero, ENNReal.zero_rpow_of_pos hp_pos] using
      hx.enorm.ennrpow_const (2 : ℝ≥0∞).toReal
  have h_integral :
      Tendsto (fun n => ∫⁻ x, ‖f n x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume)
        atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      (tendsto_lintegral_of_dominated_convergence'
        (f := fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ≥0∞))
        (fun x => ‖B x‖ₑ ^ (2 : ℝ≥0∞).toReal)
        h_pow_meas h_pow_bound hB_fin h_pow_lim)
  have h_formula (n : ℕ) :
      eLpNorm (f n) 2 volume =
        (∫⁻ x, ‖f n x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume) ^
          (1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp_zero hp_top
      (hf_memLp n).aestronglyMeasurable
  have h_norm : Tendsto (fun n => eLpNorm (f n) 2 volume) atTop (𝓝 0) := by
    simpa only [h_formula, ENNReal.zero_rpow_of_pos hp_inv_pos] using
      h_integral.ennrpow_const (1 / (2 : ℝ≥0∞).toReal)
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_norm

end PaperFormalization.Internal

end
