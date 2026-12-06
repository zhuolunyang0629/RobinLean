module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Mollifier sequence for the Section 3 representative lemmas (C¹ and Lipschitz representatives)

A fixed sequence of normalized bump kernels with radii `1/(k+1)` and `2/(k+1)`, the
corresponding mollification of a real function, and the elementary bound for a mollified
vector field that stays close to a fixed vector on the kernel's ball.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Convolution ContDiff Topology
open ContinuousLinearMap
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

/-- The mollifier sequence used for the C¹ and Lipschitz representative lemmas: radii `1/(k+1)` and `2/(k+1)`. -/
@[expose] noncomputable def section3RepBump {d : ℕ} (k : ℕ) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := ((k : ℝ) + 1)⁻¹
  rOut := 2 * ((k : ℝ) + 1)⁻¹
  rIn_pos := inv_pos.2 (by positivity)
  rIn_lt_rOut := by
    have hpos : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
    linarith

/-- The mollification `∫ ρₖ(w) f(z - w) dw` of a real function. -/
@[expose] noncomputable def section3RepMollify {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ w, (section3RepBump k).normed volume w * f (z - w)

/-- The outer radii of the mollifier sequence tend to zero. -/
theorem tendsto_section3RepBump_rOut {d : ℕ} :
    Tendsto (fun k : ℕ => (section3RepBump (d := d) k).rOut) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  simpa [section3RepBump, div_eq_mul_inv] using h

/-- The outer radius is twice the inner radius. -/
theorem section3RepBump_rOut_le {d : ℕ} (k : ℕ) :
    (section3RepBump (d := d) k).rOut ≤ 2 * (section3RepBump (d := d) k).rIn :=
  le_of_eq rfl

/-- Eventually the outer radius is below any positive bound. -/
theorem eventually_section3RepBump_rOut_lt {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, (section3RepBump (d := d) k).rOut < δ :=
  tendsto_section3RepBump_rOut.eventually (eventually_lt_nhds hδ)

/-- The mollified vector field stays within `ε` of `c` when `G` does on the kernel's ball. -/
theorem section3_rep_conv_sub_norm_le {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (k : ℕ)
    (z c : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (hint : Integrable (fun w => (section3RepBump (d := d) k).normed volume w • G (z - w)))
    (hG : ∀ᵐ u ∂volume.restrict (ball z (section3RepBump (d := d) k).rOut), ‖G u - c‖ ≤ ε) :
    ‖(∫ w, (section3RepBump (d := d) k).normed volume w • G (z - w)) - c‖ ≤ ε := by
  set ρ := section3RepBump (d := d) k
  have hρint : Integrable (ρ.normed volume) volume := ρ.integrable_normed
  have hc : (∫ w, ρ.normed volume w • c) = c := by
    rw [integral_smul_const, ρ.integral_normed, one_smul]
  have hsub : (∫ w, ρ.normed volume w • (G (z - w) - c)) =
      (∫ w, ρ.normed volume w • G (z - w)) - c := by
    simp_rw [smul_sub]
    rw [integral_sub hint (hρint.smul_const c), hc]
  have hG' : ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      z - w ∈ ball z ρ.rOut → ‖G (z - w) - c‖ ≤ ε :=
    (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_ball).1 hG)
  rw [← hsub]
  calc ‖∫ w, ρ.normed volume w • (G (z - w) - c)‖ ≤ ∫ w, ρ.normed volume w * ε :=
        norm_integral_le_of_norm_le (hρint.mul_const ε) (by
          filter_upwards [hG'] with w hw
          rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed w)]
          by_cases hw0 : ρ.normed volume w = 0
          · simp [hw0]
          · apply mul_le_mul_of_nonneg_left _ (ρ.nonneg_normed w)
            apply hw
            have hsupp : w ∈ Function.support (ρ.normed volume) := hw0
            rw [ρ.support_normed_eq, mem_ball, dist_zero_right] at hsupp
            rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
            exact hsupp)
    _ = ε := by rw [integral_mul_const, ρ.integral_normed, one_mul]

end PaperFormalization.Internal

end
