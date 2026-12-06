module

public import PaperFormalization.Internal.Section3LocalChartDeriv
import PaperFormalization.Internal.Section3LocalChartGraph
import PaperFormalization.Internal.Section3AffineGeometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Section 3 local chart: norm, Jacobian and Lipschitz bounds of the chart -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

open PaperFormalization.Section3

section Bounds

variable {n : ℕ}

theorem section3LocalChartEll_norm_le {R c₁ c₂ r : ℝ} (hr : 0 < r) (hc₂ : 0 < c₂)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2) :
    ‖section3LocalChartEll h Q ξ r z‖ ≤ 3 * c₂ := by
  have hp := hball (section3LocalChartPoint_mem hr Q ξ hz)
  have hlam := section3LocalChartLam_mem hr Q hz
  have hD0 := section3_graph_deriv_norm_le hg hc₂ 0 hp
  have hD1 := section3_graph_deriv_norm_le hg hc₂ 1 hp
  have hsub := norm_sub_le (fderiv ℝ (h 0) (section3LocalChartPoint Q ξ r z))
    (fderiv ℝ (h 1) (section3LocalChartPoint Q ξ r z))
  have hsm : ‖section3LocalChartLam Q r z •
      (fderiv ℝ (h 0) (section3LocalChartPoint Q ξ r z) -
        fderiv ℝ (h 1) (section3LocalChartPoint Q ξ r z))‖ ≤ 2 * c₂ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam.1]
    nlinarith [norm_nonneg (fderiv ℝ (h 0) (section3LocalChartPoint Q ξ r z) -
      fderiv ℝ (h 1) (section3LocalChartPoint Q ξ r z))]
  have hadd := norm_add_le (fderiv ℝ (h 1) (section3LocalChartPoint Q ξ r z))
    (section3LocalChartLam Q r z • (fderiv ℝ (h 0) (section3LocalChartPoint Q ξ r z) -
      fderiv ℝ (h 1) (section3LocalChartPoint Q ξ r z)))
  rw [section3LocalChartEll]
  linarith

theorem section3LocalChartMu_bounds {κ₁ κ₂ ε r : ℝ} (hr : 0 < r)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ}
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)}
    (hthick : ∀ t ∈ Metric.ball ξ (2 * r),
      κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2) :
    κ₁ / 2 ≤ section3LocalChartMu ε h Q ξ r z ∧ section3LocalChartMu ε h Q ξ r z ≤ κ₂ / 2 := by
  obtain ⟨h1, h2⟩ := hthick _ (section3LocalChartPoint_mem hr Q ξ hz)
  have hr2 : 0 < 2 * r ^ 2 := by positivity
  simp only [section3LocalChartMu, section4FlatteningDelta]
  constructor
  · rw [le_div_iff₀ hr2]
    nlinarith
  · rw [div_le_iff₀ hr2]
    nlinarith

theorem section3LocalChartEll_sub_norm_le {R c₁ c₂ r : ℝ} (hr : 0 < r) (hc₂ : 0 < c₂)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (hsix : ∀ t ∈ Metric.ball ξ (2 * r), ‖t‖ ≤ 6 * r)
    {z w : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2)
    (hw : w ∈ section3LocalChartSlab Q r 2) :
    ‖section3LocalChartEll h Q ξ r z - section3LocalChartEll h Q ξ r w‖ ≤
      (3 * c₂ * r + 6 * c₂) * ‖z - w‖ := by
  have hpz := section3LocalChartPoint_mem hr Q ξ hz
  have hpw := section3LocalChartPoint_mem hr Q ξ hw
  have hpq := section3LocalChartPoint_sub_norm_le hr Q ξ z w
  have hA : ∀ i, ‖fderiv ℝ (h i) (section3LocalChartPoint Q ξ r z) -
      fderiv ℝ (h i) (section3LocalChartPoint Q ξ r w)‖ ≤ c₂ * (r * ‖z - w‖) := fun i =>
    (section3LocalChart_deriv_lip hg hc₂ i (hball hpz) (hball hpw)).trans
      (mul_le_mul_of_nonneg_left hpq hc₂.le)
  have hXw : ‖fderiv ℝ (h 0) (section3LocalChartPoint Q ξ r w) -
      fderiv ℝ (h 1) (section3LocalChartPoint Q ξ r w)‖ ≤ 12 * c₂ * r := by
    have h0 := section3_graph_deriv_at_le hg hc₂ 0 (hball hpw)
    have h1 := section3_graph_deriv_at_le hg hc₂ 1 (hball hpw)
    have h6 := hsix _ hpw
    have := norm_sub_le (fderiv ℝ (h 0) (section3LocalChartPoint Q ξ r w))
      (fderiv ℝ (h 1) (section3LocalChartPoint Q ξ r w))
    nlinarith
  have hlz := section3LocalChartLam_mem hr Q hz
  have key := section3LocalChart_ell_algebra hlz.1 hlz.2 (hA 0) (hA 1)
    (section3LocalChartLam_sub_abs_le hr Q z w) hXw
  rw [section3LocalChartEll, section3LocalChartEll]
  have e : ‖z - w‖ / (2 * r) * (12 * c₂ * r) = 6 * c₂ * ‖z - w‖ := by
    field_simp
    ring
  nlinarith

theorem section3LocalChartMu_sub_abs_le {R c₁ c₂ ε r : ℝ} (hr : 0 < r) (hc₂ : 0 < c₂)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (hsix : ∀ t ∈ Metric.ball ξ (2 * r), ‖t‖ ≤ 6 * r)
    {z w : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2)
    (hw : w ∈ section3LocalChartSlab Q r 2) :
    |section3LocalChartMu ε h Q ξ r z - section3LocalChartMu ε h Q ξ r w| ≤
      6 * c₂ * ‖z - w‖ := by
  have hpz := section3LocalChartPoint_mem hr Q ξ hz
  have hpw := section3LocalChartPoint_mem hr Q ξ hw
  have hpq := section3LocalChartPoint_sub_norm_le hr Q ξ z w
  have h0 := section3LocalChart_value_lip_patch hg hc₂ hball hsix 0 hpz hpw
  have h1 := section3LocalChart_value_lip_patch hg hc₂ hball hsix 1 hpz hpw
  have e : section3LocalChartMu ε h Q ξ r z - section3LocalChartMu ε h Q ξ r w =
      ((h 0 (section3LocalChartPoint Q ξ r z) - h 0 (section3LocalChartPoint Q ξ r w)) -
        (h 1 (section3LocalChartPoint Q ξ r z) - h 1 (section3LocalChartPoint Q ξ r w))) /
          (2 * r ^ 2) := by
    simp only [section3LocalChartMu, section4FlatteningDelta]
    ring
  have hr2 : 0 < 2 * r ^ 2 := by positivity
  rw [e, abs_div, abs_of_pos hr2, div_le_iff₀ hr2]
  obtain ⟨a0, b0⟩ := abs_le.mp h0
  obtain ⟨a1, b1⟩ := abs_le.mp h1
  have hm : 6 * c₂ * r * ‖section3LocalChartPoint Q ξ r z - section3LocalChartPoint Q ξ r w‖ ≤
      6 * c₂ * r * (r * ‖z - w‖) := mul_le_mul_of_nonneg_left hpq (by positivity)
  rw [abs_le]
  constructor <;> nlinarith

theorem section3LocalChartMap_fderiv_norm_le (hn : 2 ≤ n) {R c₁ c₂ κ₁ κ₂ ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hκ₁ : 0 < κ₁)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (hthick : ∀ t ∈ Metric.ball ξ (2 * r),
      κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2) :
    ‖fderiv ℝ (section3LocalChartMap ε h a Q ξ r) z‖ ≤ (1 + 3 * c₂ + κ₂ / 2) * r := by
  rw [section3LocalChartMap_fderiv hn hε hr hR hc₁ hc₂ hg a Q hball hz, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr]
  have hB := section3LocalChartBlock_norm_le Q (section3LocalChartEll h Q ξ r z)
    (section3LocalChartMu ε h Q ξ r z)
  have hE := section3LocalChartEll_norm_le hr hc₂ hg Q hball hz
  have hM := section3LocalChartMu_bounds hr Q hthick hz
  have hMabs : |section3LocalChartMu ε h Q ξ r z| ≤ κ₂ / 2 :=
    abs_le.mpr ⟨by linarith [hM.1], hM.2⟩
  have hle : ‖section3LocalChartBlock Q (section3LocalChartEll h Q ξ r z)
      (section3LocalChartMu ε h Q ξ r z)‖ ≤ 1 + 3 * c₂ + κ₂ / 2 := by linarith
  nlinarith

theorem section3LocalChartMap_det (hn : 2 ≤ n) {R c₁ c₂ ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2) :
    LinearMap.det (fderiv ℝ (section3LocalChartMap ε h a Q ξ r) z).toLinearMap =
      r ^ n * section3LocalChartMu ε h Q ξ r z := by
  rw [section3LocalChartMap_fderiv hn hε hr hR hc₁ hc₂ hg a Q hball hz,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace_fin,
    section3LocalChartBlock_det]

theorem section3LocalChartMap_fderiv_lip (hn : 2 ≤ n) {R c₁ c₂ ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (hsix : ∀ t ∈ Metric.ball ξ (2 * r), ‖t‖ ≤ 6 * r)
    {z w : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2)
    (hw : w ∈ section3LocalChartSlab Q r 2) :
    ‖r⁻¹ • fderiv ℝ (section3LocalChartMap ε h a Q ξ r) z -
        r⁻¹ • fderiv ℝ (section3LocalChartMap ε h a Q ξ r) w‖ ≤
      (3 * c₂ * r + 12 * c₂) * ‖z - w‖ := by
  rw [section3LocalChartMap_fderiv hn hε hr hR hc₁ hc₂ hg a Q hball hz,
    section3LocalChartMap_fderiv hn hε hr hR hc₁ hc₂ hg a Q hball hw, smul_smul, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul, one_smul]
  refine (section3LocalChartBlock_sub_norm_le Q _ _ _ _).trans ?_
  have hE := section3LocalChartEll_sub_norm_le hr hc₂ hg Q hball hsix hz hw
  have hM := section3LocalChartMu_sub_abs_le (ε := ε) hr hc₂ hg Q hball hsix hz hw
  linarith

end Bounds

end PaperFormalization.Internal
