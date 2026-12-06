module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.ContinuousOn

/-! # Section 8 bonding: constants of the reference bonding function

On the compact frontier `F` of a bounded set, a function `g` that is `C¹` on an open `O ⊇ F` with
Lipschitz derivative is bounded, has bounded derivative, and is globally Lipschitz on `F`. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal

namespace PaperFormalization.Internal

theorem section8_bond_frontier_isCompact {n : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin n))) (hB : Bornology.IsBounded B) :
    IsCompact (frontier B) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (hB.closure.subset frontier_subset_closure)

/-- Bounded value, bounded derivative and global Lipschitz bound on the compact set `F`. -/
theorem section8_bond_ref_constants {n : ℕ}
    (F O : Set (EuclideanSpace ℝ (Fin n))) (hF : IsCompact F) (hO : IsOpen O) (hFO : F ⊆ O)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : ContDiffOn ℝ 1 g O) (K : ℝ≥0)
    (hK : LipschitzOnWith K (fderiv ℝ g) O) :
    ∃ Gm G1 Lg : ℝ, 0 ≤ Gm ∧ 0 ≤ G1 ∧ 0 ≤ Lg ∧ (∀ y ∈ F, |g y| ≤ Gm) ∧
      (∀ y ∈ F, ‖fderiv ℝ g y‖ ≤ G1) ∧ (∀ y ∈ F, ∀ y' ∈ F, |g y - g y'| ≤ Lg * dist y y') := by
  obtain ⟨C₁, hC₁⟩ := hF.exists_bound_of_continuousOn (hg.continuousOn.mono hFO)
  obtain ⟨C₂, hC₂⟩ := hF.exists_bound_of_continuousOn (hK.continuousOn.mono hFO)
  obtain ⟨δ, hδ, hthick⟩ := hF.exists_thickening_subset_open hO hFO
  refine ⟨|C₁|, |C₂|, max (|C₂| + K * δ) (2 * |C₁| / δ), abs_nonneg _, abs_nonneg _,
    le_max_of_le_left (by positivity), fun y hy => ?_, fun y hy => ?_, ?_⟩
  · simpa [Real.norm_eq_abs] using (hC₁ y hy).trans (le_abs_self _)
  · exact (hC₂ y hy).trans (le_abs_self _)
  intro y hy y' hy'
  by_cases hd : dist y y' < δ
  · have hball : Metric.ball y δ ⊆ O := fun z hz =>
      hthick (Metric.mem_thickening_iff.mpr ⟨y, hy, by simpa [dist_comm] using hz⟩)
    have hdiff : ∀ z ∈ Metric.ball y δ, DifferentiableAt ℝ g z := fun z hz =>
      (hg.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds (hball hz))
    have hbd : ∀ z ∈ Metric.ball y δ, ‖fderiv ℝ g z‖ ≤ |C₂| + K * δ := by
      intro z hz
      have h1 := hK.dist_le_mul z (hball hz) y (hFO hy)
      rw [dist_eq_norm, dist_eq_norm] at h1
      have h2 : ‖z - y‖ ≤ δ := by
        have := Metric.mem_ball.mp hz
        rw [dist_eq_norm] at this; linarith
      have h3 : ‖fderiv ℝ g y‖ ≤ |C₂| := (hC₂ y hy).trans (le_abs_self _)
      calc ‖fderiv ℝ g z‖ ≤ ‖fderiv ℝ g z - fderiv ℝ g y‖ + ‖fderiv ℝ g y‖ := norm_le_norm_sub_add _ _
        _ ≤ K * δ + |C₂| := by
          have : (K : ℝ) * ‖z - y‖ ≤ K * δ := mul_le_mul_of_nonneg_left h2 K.2
          linarith
        _ = _ := add_comm _ _
    have hy'b : y' ∈ Metric.ball y δ := by simpa [dist_comm] using hd
    have := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (convex_ball y δ)
      (Metric.mem_ball_self hδ) hy'b
    rw [Real.norm_eq_abs, dist_eq_norm] at *
    calc |g y - g y'| = |g y' - g y| := abs_sub_comm _ _
      _ ≤ (|C₂| + K * δ) * ‖y' - y‖ := this
      _ ≤ _ := by
        rw [← norm_neg, neg_sub] at *
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · have hd := not_lt.mp hd
    have h1 : |g y| ≤ |C₁| := by simpa [Real.norm_eq_abs] using (hC₁ y hy).trans (le_abs_self _)
    have h2 : |g y'| ≤ |C₁| := by simpa [Real.norm_eq_abs] using (hC₁ y' hy').trans (le_abs_self _)
    have h3 : |g y - g y'| ≤ 2 * |C₁| := by
      calc _ ≤ |g y| + |g y'| := abs_sub _ _
        _ ≤ _ := by linarith
    calc |g y - g y'| ≤ 2 * |C₁| := h3
      _ = (2 * |C₁| / δ) * δ := by field_simp
      _ ≤ (2 * |C₁| / δ) * dist y y' := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

end PaperFormalization.Internal

end
