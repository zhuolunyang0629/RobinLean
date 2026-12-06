module

public import PaperFormalization.Internal.Section3LocalChartMaps
import PaperFormalization.Internal.Section3FlatteningC1
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Section 3 local chart: derivative of the chart

`DΨ(z) = r • M(z)` with `M(z)` the lower block operator with entries
`∂ₜxₙ = Dh₁ + λ (Dh₀ − Dh₁)` and `δ/(2r²)` at `t(z) = ξ + r z'`. -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

open PaperFormalization.Section3

section Deriv

variable {n : ℕ}

/-- Tangential point `t(z) = ξ + r z'`. -/
noncomputable def section3LocalChartPoint
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (z : Section4FlatteningE n) :
    Section4FlatteningE (n - 1) :=
  ξ + r • (Q z).fst

/-- Vertical fraction `λ(z) = (zₙ + r)/(2r)`. -/
noncomputable def section3LocalChartLam
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (r : ℝ) (z : Section4FlatteningE n) : ℝ :=
  ((Q z).snd + r) / (2 * r)

/-- The lower-left block `∂ₜxₙ = Dh₁ + λ (Dh₀ − Dh₁)` at `t(z)`. -/
noncomputable def section3LocalChartEll (h : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (z : Section4FlatteningE n) :
    Section4FlatteningE (n - 1) →L[ℝ] ℝ :=
  fderiv ℝ (h 1) (section3LocalChartPoint Q ξ r z) +
    section3LocalChartLam Q r z • (fderiv ℝ (h 0) (section3LocalChartPoint Q ξ r z) -
      fderiv ℝ (h 1) (section3LocalChartPoint Q ξ r z))

/-- The lower-right entry `δ(t(z))/(2r²)`. -/
noncomputable def section3LocalChartMu (ε : ℝ) (h : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (z : Section4FlatteningE n) : ℝ :=
  section4FlatteningDelta ε (h 0) (h 1) (section3LocalChartPoint Q ξ r z) / (2 * r ^ 2)

theorem section3LocalChartMap_hasFDerivAt (hn : 2 ≤ n) {R c₁ c₂ ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2) :
    HasFDerivAt (section3LocalChartMap ε h a Q ξ r)
      (r • section3LocalChartBlock Q (section3LocalChartEll h Q ξ r z)
        (section3LocalChartMu ε h Q ξ r z)) z := by
  have hP1 := section3_flattening_c1 n hn ε R c₁ c₂ hε hR hc₁ hc₂ (h 0) (h 1)
    (section3LocalChart_geom_pair hg) a Q
  obtain ⟨hY, -⟩ := section3LocalChartT_mem Q hr hε hball hz
  have hXdiff : DifferentiableAt ℝ (section4FlatteningMap ε (h 0) (h 1) a Q)
      (section3LocalChartT Q ξ r ε z) :=
    (hP1.1.contDiffAt ((section4FlatteningY_isOpen Q).mem_nhds hY)).differentiableAt
      one_ne_zero
  have hX : HasFDerivAt (section4FlatteningMap ε (h 0) (h 1) a Q)
      (section4FlatteningMapDerivative ε (h 0) (h 1) Q (section3LocalChartT Q ξ r ε z))
      (section3LocalChartT Q ξ r ε z) := by
    rw [← hP1.2.2.1 _ hY]
    exact hXdiff.hasFDerivAt
  have hcomp := hX.comp z (section3LocalChartT_hasFDerivAt Q ξ r ε z)
  have heq : (section4FlatteningMapDerivative ε (h 0) (h 1) Q
      (section3LocalChartT Q ξ r ε z)).comp (section3LocalChartDiag Q r (ε / r)) =
      r • section3LocalChartBlock Q (section3LocalChartEll h Q ξ r z)
        (section3LocalChartMu ε h Q ξ r z) := by
    refine ContinuousLinearMap.ext fun v => ?_
    apply section3LocalChart_eq_of_chart Q
    · simp [section4FlatteningMapDerivative, section3LocalChartDiag_apply,
        section3LocalChartBlock_apply, section3LocalChartT_chart]
    · simp [section4FlatteningMapDerivative, section3LocalChartDiag_apply,
        section3LocalChartBlock_apply, section3LocalChartT_chart, section3LocalChartEll,
        section3LocalChartMu, section3LocalChartLam, section3LocalChartPoint]
      field_simp
      ring
  exact hcomp.congr_fderiv heq

theorem section3LocalChartMap_contDiffOn (hn : 2 ≤ n) {R c₁ c₂ ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R) :
    ContDiffOn ℝ 1 (section3LocalChartMap ε h a Q ξ r) (section3LocalChartSlab Q r 2) := by
  have hP1 := section3_flattening_c1 n hn ε R c₁ c₂ hε hR hc₁ hc₂ (h 0) (h 1)
    (section3LocalChart_geom_pair hg) a Q
  exact hP1.1.comp (section3LocalChartT_contDiff Q ξ r ε).contDiffOn
    (fun z hz => (section3LocalChartT_mem Q hr hε hball hz).1)

theorem section3LocalChartPoint_mem {r : ℝ} (hr : 0 < r)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) {z : Section4FlatteningE n}
    (hz : z ∈ section3LocalChartSlab Q r 2) :
    section3LocalChartPoint Q ξ r z ∈ Metric.ball ξ (2 * r) := by
  obtain ⟨hz1, -⟩ := hz
  rw [Metric.mem_ball, dist_eq_norm, section3LocalChartPoint, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr]
  nlinarith

theorem section3LocalChartPoint_sub_norm_le {r : ℝ} (hr : 0 < r)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (z w : Section4FlatteningE n) :
    ‖section3LocalChartPoint Q ξ r z - section3LocalChartPoint Q ξ r w‖ ≤ r * ‖z - w‖ := by
  have e : section3LocalChartPoint Q ξ r z - section3LocalChartPoint Q ξ r w =
      r • (Q (z - w)).fst := by
    simp only [section3LocalChartPoint, map_sub, WithLp.sub_fst, smul_sub]
    abel
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left (section3LocalChart_chart_norm_le Q (z - w)).1 hr.le

theorem section3LocalChartLam_mem {r : ℝ} (hr : 0 < r)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2) :
    0 ≤ section3LocalChartLam Q r z ∧ section3LocalChartLam Q r z ≤ 1 := by
  obtain ⟨-, hz2⟩ := hz
  have h2 := abs_lt.mp hz2
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  · rw [section3LocalChartLam, div_le_one (by positivity)]
    linarith

theorem section3LocalChartLam_sub_abs_le {r : ℝ} (hr : 0 < r)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (z w : Section4FlatteningE n) :
    |section3LocalChartLam Q r z - section3LocalChartLam Q r w| ≤ ‖z - w‖ / (2 * r) := by
  have e : section3LocalChartLam Q r z - section3LocalChartLam Q r w =
      (Q (z - w)).snd / (2 * r) := by
    simp only [section3LocalChartLam, map_sub, WithLp.sub_snd]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * r)]
  exact div_le_div_of_nonneg_right (section3LocalChart_chart_norm_le Q (z - w)).2
    (by positivity)

theorem section3LocalChartMap_fderiv (hn : 2 ≤ n) {R c₁ c₂ ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2) :
    fderiv ℝ (section3LocalChartMap ε h a Q ξ r) z =
      r • section3LocalChartBlock Q (section3LocalChartEll h Q ξ r z)
        (section3LocalChartMu ε h Q ξ r z) :=
  (section3LocalChartMap_hasFDerivAt hn hε hr hR hc₁ hc₂ hg a Q hball hz).fderiv

end Deriv

end PaperFormalization.Internal
