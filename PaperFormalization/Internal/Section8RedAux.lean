module

import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Section 8 RED: algebra and integrability helpers -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal

namespace PaperFormalization.Internal

/-- The datum-transferred frozen integrand equals the re-centred variable integrand. -/
theorem section8_red_integrand_eq (Γ0 Γ1 Γ00 Γ10 s0 s1 tr0 tr1 b g0 g1 ψ : ℝ) :
    (2 * (2 / (Γ00⁻¹ + Γ10⁻¹))⁻¹ * b +
      (Γ0⁻¹ * s0 * (tr0 - b) + Γ1⁻¹ * s1 * (tr1 - b) +
        (Γ0⁻¹ * (s0 - 1) + Γ1⁻¹ * (s1 - 1)) * b) +
      (-Γ0⁻¹ * s0 * g0 - Γ1⁻¹ * s1 * g1) +
      (Γ0⁻¹ - Γ00⁻¹ + Γ1⁻¹ - Γ10⁻¹) * b) * ψ =
    (2 * (1 : ℝ)⁻¹ * b + (1 : ℝ)⁻¹ * (s0 * tr0 + s1 * tr1 - 2 * b) +
      (-(1 : ℝ)⁻¹ * s0 * (tr0 + 1 / Γ0 * (g0 - tr0)) -
        (1 : ℝ)⁻¹ * s1 * (tr1 + 1 / Γ1 * (g1 - tr1)))) * ψ := by
  rw [inv_div]
  simp only [inv_one, one_div]
  ring

/-- A pointwise-bounded a.e.-strongly-measurable function on a ball is `L^∞`. -/
theorem section8_red_memLp_top {d : ℕ} {R : ℝ} (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (hk : AEStronglyMeasurable k (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)))
    (K : ℝ) (hb : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, |k t| ≤ K) :
    MemLp k ⊤ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) := by
  apply memLp_top_of_bound hk K
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with t ht
  simpa [Real.norm_eq_abs] using hb t ht

/-- The variable `G₁` is `L²` from `L²` traces/average and `L^∞` coefficients. -/
theorem section8_red_memLp_g1 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {tr0 tr1 b c0 c1 c2 : α → ℝ}
    (h0 : MemLp tr0 2 μ) (h1 : MemLp tr1 2 μ) (hb : MemLp b 2 μ)
    (k0 : MemLp c0 ⊤ μ) (k1 : MemLp c1 ⊤ μ) (k2 : MemLp c2 ⊤ μ) :
    MemLp (fun t => c0 t * (tr0 t - b t) + c1 t * (tr1 t - b t) + c2 t * b t) 2 μ := by
  have e0 : MemLp (fun t => c0 t * (tr0 t - b t)) 2 μ := k0.mul (h0.sub hb)
  have e1 : MemLp (fun t => c1 t * (tr1 t - b t)) 2 μ := k1.mul (h1.sub hb)
  have e2 : MemLp (fun t => c2 t * b t) 2 μ := k2.mul hb
  exact (e0.add e1).add e2

/-- Local integrability of the variable `G₂` from the frozen one and the `L²` traces. -/
theorem section8_red_locInt {d : ℕ} {R : ℝ} {G tr0 tr1 k0 k1 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : LocallyIntegrableOn G (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) volume)
    (h0 : MemLp tr0 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)))
    (h1 : MemLp tr1 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)))
    (c0 : MemLp k0 ⊤ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)))
    (c1 : MemLp k1 ⊤ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))) :
    LocallyIntegrableOn (fun t => G t + k0 t * tr0 t + k1 t * tr1 t)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) volume := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have e0 : MemLp (fun t => k0 t * tr0 t) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) := c0.mul h0
  have e1 : MemLp (fun t => k1 t * tr1 t) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) := c1.mul h1
  have i0 : IntegrableOn (fun t => k0 t * tr0 t) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
    e0.integrable one_le_two
  have i1 : IntegrableOn (fun t => k1 t * tr1 t) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
    e1.integrable one_le_two
  exact (hG.add i0.locallyIntegrableOn).add i1.locallyIntegrableOn

end PaperFormalization.Internal

end
