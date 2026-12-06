module

public import PaperFormalization.Internal.Section5UHReducedPointwiseAe
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Crude weighted producer (variable `Γ`): pointwise lemmas

Variable-coefficient analogues of the `section5_rd_*` pointwise lemmas
(`Section5UHReducedData*`): the constant `γ` in the flux `G₂` becomes `Γᵢ(t)`, the dimensional-reduction
constant is a single `CS0`, and the extra term `(Γ₀(t)⁻¹ − Γ₀(0)⁻¹ + Γ₁(t)⁻¹ − Γ₁(0)⁻¹) b` is first order. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff
open PaperFormalization PaperFormalization.Section4 PaperFormalization.Sobolev

namespace PaperFormalization.Internal

theorem section8_swc_G2_bound (γ₀ γ₁ γ₂ M0 M1 K rθ s0 s1 g0 g1 : ℝ) (hγ₀ : 0 < γ₀)
    (h1 : γ₀ ≤ γ₁) (h2 : γ₀ ≤ γ₂)
    (hs0 : 0 ≤ s0) (hs1 : 0 ≤ s1) (hs0le : s0 ≤ 1 + M0) (hs1le : s1 ≤ 1 + M1)
    (hg0 : |g0| ≤ K * rθ) (hg1 : |g1| ≤ K * rθ) (hK : 0 ≤ K) (hrθ : 0 ≤ rθ) (hM0 : 0 ≤ M0)
    (hM1 : 0 ≤ M1) :
    |-γ₁⁻¹ * s0 * g0 - γ₂⁻¹ * s1 * g1| ≤ γ₀⁻¹ * ((1 + M0) + (1 + M1)) * K * rθ := by
  have hγ1 : 0 < γ₁ := lt_of_lt_of_le hγ₀ h1
  have hγ2 : 0 < γ₂ := lt_of_lt_of_le hγ₀ h2
  have hinv1 : γ₁⁻¹ ≤ γ₀⁻¹ := inv_anti₀ hγ₀ h1
  have hinv2 : γ₂⁻¹ ≤ γ₀⁻¹ := inv_anti₀ hγ₀ h2
  have hKr : 0 ≤ K * rθ := mul_nonneg hK hrθ
  have t0 : |γ₁⁻¹ * s0 * g0| ≤ γ₀⁻¹ * (1 + M0) * (K * rθ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hγ1.le), abs_of_nonneg hs0]
    gcongr
  have t1 : |γ₂⁻¹ * s1 * g1| ≤ γ₀⁻¹ * (1 + M1) * (K * rθ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hγ2.le), abs_of_nonneg hs1]
    gcongr
  have e : -γ₁⁻¹ * s0 * g0 - γ₂⁻¹ * s1 * g1 = -(γ₁⁻¹ * s0 * g0) - γ₂⁻¹ * s1 * g1 := by ring
  rw [e]
  calc |-(γ₁⁻¹ * s0 * g0) - γ₂⁻¹ * s1 * g1| ≤ |-(γ₁⁻¹ * s0 * g0)| + |γ₂⁻¹ * s1 * g1| := abs_sub _ _
    _ ≤ γ₀⁻¹ * (1 + M0) * (K * rθ) + γ₀⁻¹ * (1 + M1) * (K * rθ) := by rw [abs_neg]; linarith
    _ = _ := by ring

theorem section8_swc_inv_lip {d : ℕ} (R γ₀ Λ : ℝ) (hR : 0 < R) (hγ₀ : 0 < γ₀)
    (Γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hlow : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, γ₀ ≤ Γ t)
    (hC1 : ContDiffOn ℝ 1 Γ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))
    (hder : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ Γ t‖ ≤ Λ) :
    ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, |(Γ t)⁻¹ - (Γ 0)⁻¹| ≤ Λ / γ₀ ^ 2 * ‖t‖ := by
  intro t ht
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    Metric.mem_ball_self hR
  have hdiff : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, DifferentiableAt ℝ Γ x :=
    fun x hx => (hC1.differentiableOn one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
  have hmv := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) R).norm_image_sub_le_of_norm_fderiv_le
    hdiff hder h0 ht
  rw [sub_zero, Real.norm_eq_abs] at hmv
  have ha := hlow t ht
  have hb := hlow 0 h0
  have hapos : 0 < Γ t := lt_of_lt_of_le hγ₀ ha
  have hbpos : 0 < Γ 0 := lt_of_lt_of_le hγ₀ hb
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hder 0 h0)
  have hprod : γ₀ ^ 2 ≤ Γ t * Γ 0 := by nlinarith
  rw [inv_sub_inv hapos.ne' hbpos.ne', abs_div, abs_of_pos (mul_pos hapos hbpos),
    div_le_iff₀ (mul_pos hapos hbpos), abs_sub_comm]
  calc |Γ t - Γ 0| ≤ Λ * ‖t‖ := hmv
    _ = Λ / γ₀ ^ 2 * ‖t‖ * γ₀ ^ 2 := by field_simp
    _ ≤ Λ / γ₀ ^ 2 * ‖t‖ * (Γ t * Γ 0) := by gcongr

end PaperFormalization.Internal
