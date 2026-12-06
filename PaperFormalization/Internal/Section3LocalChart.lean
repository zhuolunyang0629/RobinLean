module

public import PaperFormalization.Internal.Section3LocalChartStatement
import PaperFormalization.Internal.Section3PatchGeometry
import PaperFormalization.Internal.Section3LocalChartBijection
import PaperFormalization.Internal.Section3LocalChartBounds
import PaperFormalization.Internal.Section3LocalChartInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Section 3 local chart

Proof of `section3_local_chart_statement`: constants `κ = κ₁/2` and
`K = 1 + κ₂ + c₂(2R + 15) + (2 + 6c₂)/κ₁` with `κ₁, κ₂` from the admissible patch geometry (`section3_patch_geometry`). -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

open PaperFormalization.Section3

theorem section3_local_chart : section3_local_chart_statement := by
  intro n hn R c₁ c₂ hR hc₁ hc₂
  obtain ⟨κ₁, κ₂, hκ₁, hκ₁₂, hD1⟩ := section3_patch_geometry (n - 1) R c₁ c₂ hR hc₁ hc₂
  have hK0 : 0 ≤ c₂ * (2 * R + 15) := by positivity
  have hK1 : 0 ≤ (2 + 6 * c₂) / κ₁ := by positivity
  refine ⟨κ₁ / 2, 1 + κ₂ + c₂ * (2 * R + 15) + (2 + 6 * c₂) / κ₁, by positivity,
    by linarith, ?_⟩
  intro ε h a Q ξ hε hg hξ r hlegal T Ψ P
  obtain ⟨hr, -, -, hrR, hball, -, -, hthick⟩ := hD1 ε h ξ hε hg hξ hlegal
  have hsix : ∀ t ∈ Metric.ball ξ (2 * r), ‖t‖ ≤ 6 * r := fun t ht => (hthick t ht).1
  have hlow : ∀ t ∈ Metric.ball ξ (2 * r), κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t :=
    fun t ht => (hthick t ht).2.1
  have htwo : ∀ t ∈ Metric.ball ξ (2 * r),
      κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2 :=
    fun t ht => (hthick t ht).2
  have hKinv : (1 + (2 + 6 * c₂) / κ₁) / r ≤
      (1 + κ₂ + c₂ * (2 * R + 15) + (2 + 6 * c₂) / κ₁) / r :=
    div_le_div_of_nonneg_right (by linarith) hr.le
  refine ⟨fun ρ hρ hρ2 => ?_, ?_, fun z hz => ?_, fun z hz => ?_, fun z hz w hw => ?_,
    section3LocalChartInv ε h a Q ξ r, ?_, fun z hz => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx y hy => ?_⟩
  · exact section3LocalChartMap_bijOn hn hε hr hc₁ hg a Q
      ((Metric.ball_subset_ball (by nlinarith)).trans hball)
  · exact section3LocalChartMap_contDiffOn hn hε hr hR hc₁ hc₂ hg a Q hball
  · have hb := section3LocalChartMap_fderiv_norm_le hn hε hr hR hc₁ hc₂ hκ₁ hg a Q hball htwo hz
    have hc : (1 + 3 * c₂ + κ₂ / 2) * r ≤
        (1 + κ₂ + c₂ * (2 * R + 15) + (2 + 6 * c₂) / κ₁) * r := by
      apply mul_le_mul_of_nonneg_right _ hr.le
      nlinarith
    exact hb.trans hc
  · have hdet : LinearMap.det (fderiv ℝ Ψ z).toLinearMap =
        r ^ n * section3LocalChartMu ε h Q ξ r z :=
      section3LocalChartMap_det hn hε hr hR hc₁ hc₂ hg a Q hball hz
    have hμ := section3LocalChartMu_bounds hr Q htwo hz
    have hrn : 0 < r ^ n := pow_pos hr n
    have hμpos : 0 < section3LocalChartMu ε h Q ξ r z := by linarith [hμ.1]
    rw [hdet, abs_of_pos (mul_pos hrn hμpos)]
    have h1 := mul_le_mul_of_nonneg_left hμ.1 hrn.le
    have h2 := mul_le_mul_of_nonneg_left hμ.2 hrn.le
    constructor
    · linarith
    · nlinarith
  · have hl := section3LocalChartMap_fderiv_lip hn hε hr hR hc₁ hc₂ hg a Q hball hsix hz hw
    have hc : 3 * c₂ * r + 12 * c₂ ≤ 1 + κ₂ + c₂ * (2 * R + 15) + (2 + 6 * c₂) / κ₁ := by
      nlinarith
    exact hl.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  · exact section3LocalChartInv_contDiffOn hn hε hR hc₁ hc₂ hg a Q ξ
  · exact section3LocalChart_left_inv hε hr hc₁ hg a Q hball hz
  · exact section3LocalChart_right_inv hε hr hc₁ hg a Q ξ hx
  · exact (section3LocalChartInv_fderiv_norm_le hε hr hc₂ hκ₁ hg a Q hlow hx).trans hKinv
  · exact (section3LocalChartInv_lip hε hr hc₂ hκ₁ hg a Q hlow hx hy).trans
      (mul_le_mul_of_nonneg_right hKinv (norm_nonneg _))

end PaperFormalization.Internal
