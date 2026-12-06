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

/-! # Section 8 mean control (variable bonding): scalar steps

Pointwise face-error bound with the Robin weights `1/Γᵢ(t)` and the Robin-weighted centre
`cΓ = ((Γ₁+ε/2) g₀ + (Γ₀+ε/2) g₁)/(ε+Γ₀+Γ₁)`, and the final arithmetic.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

/-- Pointwise bound of the weighted face error. -/
theorem s8MC_face_pointwise {tr0 tr1 g0 g1 g00 g10 s0 s1 w0 w1 q0 q1 φ m γ₀ c₂ b r Gr : ℝ}
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (hγ₀ : 0 < γ₀) (hc₂ : 0 ≤ c₂) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hs0l : 1 ≤ s0) (hs0u : s0 ≤ 1 + c₂) (hs1l : 1 ≤ s1) (hs1u : s1 ≤ 1 + c₂)
    (hds : |s0 - s1| ≤ 5 * c₂ * r)
    (hw0 : 0 ≤ w0) (hw0u : w0 ≤ γ₀⁻¹) (hw1 : 0 ≤ w1) (hw1u : w1 ≤ γ₀⁻¹)
    (hx0 : |q0 * w0 - 1| ≤ b * r) (hx1 : |q1 * w1 - 1| ≤ b * r)
    (hq : 2 * γ₀ ≤ q0 + q1)
    (hG : |g00 - g0| + |g10 - g1| ≤ Gr) :
    |w0 * ((tr0 - g0) * φ) * s0 + w1 * ((tr1 - g1) * φ) * s1 -
        (m - (q1 * g00 + q0 * g10) / (q0 + q1)) * (φ * (w0 * s0 + w1 * s1))| ≤
      (1 + c₂) / γ₀ * (|tr0 - m| + |tr1 - m|) +
        (2 * b * (1 + c₂) + 5 * c₂) / (2 * γ₀) * (r * |g00 - g10|) + (1 + c₂) / γ₀ * Gr := by
  have hqpos : 0 < q0 + q1 := by linarith
  have hkey : w0 * ((tr0 - g0) * φ) * s0 + w1 * ((tr1 - g1) * φ) * s1 -
        (m - (q1 * g00 + q0 * g10) / (q0 + q1)) * (φ * (w0 * s0 + w1 * s1)) =
      φ * (w0 * s0 * (tr0 - m) + w1 * s1 * (tr1 - m) + w0 * s0 * (g00 - g0) +
        w1 * s1 * (g10 - g1) +
        (g00 - g10) * ((q1 * w1) * s1 - (q0 * w0) * s0) / (q0 + q1)) := by
    field_simp
    ring
  rw [hkey, abs_mul, abs_of_nonneg hφ0]
  have hws0 : 0 ≤ w0 * s0 ∧ w0 * s0 ≤ (1 + c₂) / γ₀ := by
    refine ⟨by positivity, ?_⟩
    calc w0 * s0 ≤ γ₀⁻¹ * (1 + c₂) := mul_le_mul hw0u hs0u (by linarith) (by positivity)
      _ = _ := by field_simp
  have hws1 : 0 ≤ w1 * s1 ∧ w1 * s1 ≤ (1 + c₂) / γ₀ := by
    refine ⟨by positivity, ?_⟩
    calc w1 * s1 ≤ γ₀⁻¹ * (1 + c₂) := mul_le_mul hw1u hs1u (by linarith) (by positivity)
      _ = _ := by field_simp
  have e1 : |w0 * s0 * (tr0 - m)| ≤ (1 + c₂) / γ₀ * |tr0 - m| := by
    rw [abs_mul, abs_of_nonneg hws0.1]
    exact mul_le_mul_of_nonneg_right hws0.2 (abs_nonneg _)
  have e2 : |w1 * s1 * (tr1 - m)| ≤ (1 + c₂) / γ₀ * |tr1 - m| := by
    rw [abs_mul, abs_of_nonneg hws1.1]
    exact mul_le_mul_of_nonneg_right hws1.2 (abs_nonneg _)
  have e3 : |w0 * s0 * (g00 - g0)| ≤ (1 + c₂) / γ₀ * |g00 - g0| := by
    rw [abs_mul, abs_of_nonneg hws0.1]
    exact mul_le_mul_of_nonneg_right hws0.2 (abs_nonneg _)
  have e4 : |w1 * s1 * (g10 - g1)| ≤ (1 + c₂) / γ₀ * |g10 - g1| := by
    rw [abs_mul, abs_of_nonneg hws1.1]
    exact mul_le_mul_of_nonneg_right hws1.2 (abs_nonneg _)
  have hxs : |(q1 * w1) * s1 - (q0 * w0) * s0| ≤ (2 * b * (1 + c₂) + 5 * c₂) * r := by
    have hid : (q1 * w1) * s1 - (q0 * w0) * s0 =
        (q1 * w1 - 1) * s1 - (q0 * w0 - 1) * s0 + (s1 - s0) := by ring
    rw [hid]
    have f1 : |(q1 * w1 - 1) * s1| ≤ b * r * (1 + c₂) := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < s1)]
      exact mul_le_mul hx1 hs1u (by linarith) (by positivity)
    have f0 : |(q0 * w0 - 1) * s0| ≤ b * r * (1 + c₂) := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < s0)]
      exact mul_le_mul hx0 hs0u (by linarith) (by positivity)
    have f2 : |s1 - s0| ≤ 5 * c₂ * r := by rw [abs_sub_comm]; exact hds
    have t1 := abs_add_le ((q1 * w1 - 1) * s1 - (q0 * w0 - 1) * s0) (s1 - s0)
    have t2 := abs_sub ((q1 * w1 - 1) * s1) ((q0 * w0 - 1) * s0)
    nlinarith
  have e5 : |(g00 - g10) * ((q1 * w1) * s1 - (q0 * w0) * s0) / (q0 + q1)| ≤
      (2 * b * (1 + c₂) + 5 * c₂) / (2 * γ₀) * (r * |g00 - g10|) := by
    rw [abs_div, abs_of_pos hqpos, abs_mul]
    have hK : 0 ≤ (2 * b * (1 + c₂) + 5 * c₂) := by positivity
    calc |g00 - g10| * |(q1 * w1) * s1 - (q0 * w0) * s0| / (q0 + q1)
        ≤ |g00 - g10| * ((2 * b * (1 + c₂) + 5 * c₂) * r) / (2 * γ₀) := by
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hxs (abs_nonneg _))
            (by positivity) hq
      _ = _ := by field_simp
  have hin : |w0 * s0 * (tr0 - m) + w1 * s1 * (tr1 - m) + w0 * s0 * (g00 - g0) +
        w1 * s1 * (g10 - g1) + (g00 - g10) * ((q1 * w1) * s1 - (q0 * w0) * s0) / (q0 + q1)| ≤
      (1 + c₂) / γ₀ * (|tr0 - m| + |tr1 - m|) +
        (2 * b * (1 + c₂) + 5 * c₂) / (2 * γ₀) * (r * |g00 - g10|) + (1 + c₂) / γ₀ * Gr := by
    have t1 := abs_add_le (w0 * s0 * (tr0 - m) + w1 * s1 * (tr1 - m) + w0 * s0 * (g00 - g0) +
      w1 * s1 * (g10 - g1)) ((g00 - g10) * ((q1 * w1) * s1 - (q0 * w0) * s0) / (q0 + q1))
    have t2 := abs_add_le (w0 * s0 * (tr0 - m) + w1 * s1 * (tr1 - m) + w0 * s0 * (g00 - g0))
      (w1 * s1 * (g10 - g1))
    have t3 := abs_add_le (w0 * s0 * (tr0 - m) + w1 * s1 * (tr1 - m)) (w0 * s0 * (g00 - g0))
    have t4 := abs_add_le (w0 * s0 * (tr0 - m)) (w1 * s1 * (tr1 - m))
    have hGc := mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℝ) ≤ (1 + c₂) / γ₀)
    nlinarith
  calc φ * |w0 * s0 * (tr0 - m) + w1 * s1 * (tr1 - m) + w0 * s0 * (g00 - g0) +
        w1 * s1 * (g10 - g1) + (g00 - g10) * ((q1 * w1) * s1 - (q0 * w0) * s0) / (q0 + q1)| ≤
      1 * _ := mul_le_mul hφ1 hin (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

end PaperFormalization.Internal

end
