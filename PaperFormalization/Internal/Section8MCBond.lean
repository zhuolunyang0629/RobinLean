module

public import PaperFormalization.Internal.Section8MCArith
public import PaperFormalization.Internal.Section8StatementsTop
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Set
import Mathlib.Tactic.FinCases

/-! # Section 8 mean control (variable bonding): bonding facts

Lipschitz bound and weight deviation from the quantitative face bonding class `s8FaceBonding`,
and the lower bound of the weighted normalizing integral.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

/-- The bonding function is `Λ`-Lipschitz at the origin of the ball. -/
theorem s8MC_bond_lip {d : ℕ} {R Λ : ℝ} {G : E d → ℝ} (hR : 0 < R)
    (hC : ContDiffOn ℝ 1 G (Metric.ball 0 R)) (hd : ∀ t ∈ Metric.ball (0 : E d) R,
      ‖fderiv ℝ G t‖ ≤ Λ) {t : E d} (ht : t ∈ Metric.ball (0 : E d) R) :
    |G t - G 0| ≤ Λ * ‖t‖ := by
  have hdiff : ∀ x ∈ Metric.ball (0 : E d) R, DifferentiableAt ℝ G x := fun x hx =>
    (hC.differentiableOn one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hd (convex_ball (0 : E d) R)
    (Metric.mem_ball_self hR) ht
  rw [Real.norm_eq_abs, sub_zero] at this
  exact this

/-- Deviation of a Robin weight from its centre value on the patch. -/
theorem s8MC_weight_dev {Γ₀ γt γ₀ Λ ε r R : ℝ} (hγ₀ : 0 < γ₀) (hγt : γ₀ ≤ γt) (hr : 0 < r)
    (hε : 0 < ε) (hΛ : 0 ≤ Λ) (hdev : |Γ₀ - γt| ≤ Λ * (5 * r)) (hε16 : ε ≤ 16 * r ^ 2)
    (hrR : r ≤ R / 2) :
    |(Γ₀ + ε / 2) * γt⁻¹ - 1| ≤ (5 * Λ + 4 * R) / γ₀ * r := by
  have hγt0 : 0 < γt := lt_of_lt_of_le hγ₀ hγt
  have hid : (Γ₀ + ε / 2) * γt⁻¹ - 1 = (Γ₀ - γt + ε / 2) / γt := by
    field_simp
    ring
  rw [hid, abs_div, abs_of_pos hγt0]
  have h1 : |Γ₀ - γt + ε / 2| ≤ (5 * Λ + 4 * R) * r := by
    have := abs_add_le (Γ₀ - γt) (ε / 2)
    rw [abs_of_pos (by linarith : (0 : ℝ) < ε / 2)] at this
    nlinarith
  rw [div_le_iff₀ hγt0]
  calc |Γ₀ - γt + ε / 2| ≤ (5 * Λ + 4 * R) * r := h1
    _ = (5 * Λ + 4 * R) / γ₀ * r * γ₀ := by field_simp
    _ ≤ (5 * Λ + 4 * R) / γ₀ * r * γt := by
        apply mul_le_mul_of_nonneg_left hγt
        have : 0 ≤ 5 * Λ + 4 * R := by
          have : 0 ≤ R := by linarith
          linarith
        positivity

/-- Lower bound of the weighted normalizing integral. -/
theorem s8MC_phi_weighted_lower {d : ℕ} {R Λ X : ℝ} (hΛ : 0 < Λ) {φ s₀ s₁ w₀ w₁ : E d → ℝ}
    (hI0 : IntegrableOn (fun t => φ t * (w₀ t * s₀ t + w₁ t * s₁ t)) (Metric.ball 0 R))
    (hI : IntegrableOn (fun t => φ t * (s₀ t + s₁ t)) (Metric.ball 0 R))
    (hφ : ∀ t ∈ Metric.ball (0 : E d) R, 0 ≤ φ t)
    (hs : ∀ t ∈ Metric.ball (0 : E d) R, 0 ≤ s₀ t ∧ 0 ≤ s₁ t)
    (hw : ∀ t ∈ Metric.ball (0 : E d) R, Λ⁻¹ ≤ w₀ t ∧ Λ⁻¹ ≤ w₁ t)
    (hΦ : X ≤ ∫ t in Metric.ball 0 R, φ t * (s₀ t + s₁ t)) :
    Λ⁻¹ * X ≤ ∫ t in Metric.ball 0 R, φ t * (w₀ t * s₀ t + w₁ t * s₁ t) := by
  calc Λ⁻¹ * X ≤ Λ⁻¹ * ∫ t in Metric.ball 0 R, φ t * (s₀ t + s₁ t) :=
        mul_le_mul_of_nonneg_left hΦ (by positivity)
    _ = ∫ t in Metric.ball 0 R, Λ⁻¹ * (φ t * (s₀ t + s₁ t)) := (integral_const_mul _ _).symm
    _ ≤ _ := by
        refine setIntegral_mono_on (hI.const_mul _) hI0 Metric.isOpen_ball.measurableSet
          fun t ht => ?_
        obtain ⟨h0, h1⟩ := hw t ht
        obtain ⟨s0, s1⟩ := hs t ht
        have := hφ t ht
        calc Λ⁻¹ * (φ t * (s₀ t + s₁ t)) = φ t * (Λ⁻¹ * s₀ t + Λ⁻¹ * s₁ t) := by ring
          _ ≤ φ t * (w₀ t * s₀ t + w₁ t * s₁ t) := by
            gcongr

/-- Splitting the integral of the combined face integrand. -/
theorem s8MC_integral_split {d : ℕ} {μ : Measure (E d)} {A₀ A₁ Φ : E d → ℝ} {c : ℝ}
    (h₀ : Integrable A₀ μ) (h₁ : Integrable A₁ μ) (hΦ : Integrable Φ μ) :
    ∫ t, ((A₀ t + A₁ t) - c * Φ t) ∂μ = (∫ t, A₀ t ∂μ + ∫ t, A₁ t ∂μ) - c * ∫ t, Φ t ∂μ := by
  have hA : Integrable (fun t => A₀ t + A₁ t) μ := h₀.add h₁
  have hC : Integrable (fun t => c * Φ t) μ := hΦ.const_mul c
  rw [integral_sub hA hC, integral_add h₀ h₁, integral_const_mul]

end PaperFormalization.Internal

end
