module

public import PaperFormalization.Internal.GT836ConormalChartInverse
public import PaperFormalization.Internal.GT836ConormalChartDet
public import PaperFormalization.Internal.GT836ConormalChartNorms

/-! # Conormal chart: inverse, Lipschitz, C¹,β and determinant estimates of the chart -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem gt836_chart_estimates {n : ℕ} {β : ℝ≥0} (hβ1 : β ≤ 1) {s L₀ H : ℝ} (hs : 0 < s)
    (hL₀ : 0 ≤ L₀) (hH : 0 ≤ H)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨC : ContDiffOn ℝ 1 Ψ (Metric.ball 0 s)) (hΨ0 : Ψ 0 = 0)
    (hD : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ‖fderiv ℝ Ψ y‖ ≤ L₀)
    (hHo : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      ∀ y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      ‖fderiv ℝ Ψ y - fderiv ℝ Ψ y'‖ ≤ H * dist y y' ^ (β : ℝ))
    (hA₀ : ∀ v, ‖v‖ ≤ ‖fderiv ℝ Ψ 0 v‖)
    (hsmall : H * s ^ (β : ℝ) ≤ 1 / 2) :
    ∃ χ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      IsOpen (Ψ '' Metric.ball 0 s) ∧ Set.BijOn Ψ (Metric.ball 0 s) (Ψ '' Metric.ball 0 s) ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, χ (Ψ y) = y) ∧
      (∀ x ∈ Ψ '' Metric.ball 0 s, Ψ (χ x) = x) ∧
      ContDiffOn ℝ 1 χ (Ψ '' Metric.ball 0 s) ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ‖Ψ y‖ ≤ L₀ * s) ∧
      LipschitzOnWith (Real.toNNReal L₀) Ψ (Metric.ball 0 s) ∧
      LipschitzOnWith 2 χ (Ψ '' Metric.ball 0 s) ∧
      (∀ x ∈ Ψ '' Metric.ball 0 s, ‖χ x‖ ≤ s) ∧
      (∀ x ∈ Ψ '' Metric.ball 0 s, ‖fderiv ℝ χ x‖ ≤ 2) ∧
      (∀ x ∈ Ψ '' Metric.ball 0 s, ∀ x' ∈ Ψ '' Metric.ball 0 s,
        ‖fderiv ℝ χ x - fderiv ℝ χ x'‖ ≤ 8 * H * dist x x' ^ (β : ℝ)) ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ∀ v,
        fderiv ℝ χ (Ψ y) (fderiv ℝ Ψ y v) = v ∧ fderiv ℝ Ψ y (fderiv ℝ χ (Ψ y) v) = v) ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
        ∀ y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
        ‖fderiv ℝ χ (Ψ y) - fderiv ℝ χ (Ψ y')‖ ≤ 4 * H * dist y y' ^ (β : ℝ)) ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
        1 / 2 ^ n ≤ |LinearMap.det (fderiv ℝ Ψ y).toLinearMap|) := by
  set U := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s with hU
  have h0U : (0 : EuclideanSpace ℝ (Fin n)) ∈ U := Metric.mem_ball_self hs
  have hclose : ∀ y ∈ U, ‖fderiv ℝ Ψ y - fderiv ℝ Ψ 0‖ ≤ 1 / 2 := by
    intro y hy
    refine (hHo y hy 0 h0U).trans (le_trans ?_ hsmall)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (le_of_lt (Metric.mem_ball.mp hy)) β.coe_nonneg) hH
  obtain ⟨χ, hopen, hbij, hleft, hright, hχC, hexp, heq⟩ :=
    gt836_chart_local_inverse Metric.isOpen_ball (convex_ball 0 s) hΨC (fderiv ℝ Ψ 0) hA₀
      hclose
  have hmemU : ∀ x ∈ Ψ '' U, χ x ∈ U := by
    rintro x ⟨y, hy, rfl⟩
    rw [hleft y hy]
    exact hy
  have hdiff : ∀ y ∈ U, DifferentiableAt ℝ Ψ y := fun y hy =>
    (hΨC.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt one_ne_zero
  have hLip : LipschitzOnWith (Real.toNNReal L₀) Ψ U :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin n)) s).lipschitzOnWith_of_nnnorm_fderiv_le hdiff
      fun y hy => by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hL₀, coe_nnnorm]
        exact hD y hy
  have hB : ∀ y ∈ U, ∀ y' ∈ U,
      ‖fderiv ℝ χ (Ψ y) - fderiv ℝ χ (Ψ y')‖ ≤ 4 * H * dist y y' ^ (β : ℝ) := by
    intro y hy y' hy'
    obtain ⟨e, he, hχ, hn⟩ := heq y hy
    obtain ⟨e', he', hχ', hn'⟩ := heq y' hy'
    rw [hχ, hχ']
    refine (gt836_chart_symm_sub_norm_le e e').trans ?_
    rw [he, he']
    have h3 := hHo y' hy' y hy
    rw [dist_comm] at h3
    have hd0 : 0 ≤ H * dist y y' ^ (β : ℝ) := mul_nonneg hH (Real.rpow_nonneg dist_nonneg _)
    calc ‖(e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
          ‖fderiv ℝ Ψ y' - fderiv ℝ Ψ y‖ *
          ‖(e'.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖
        ≤ 2 * (H * dist y y' ^ (β : ℝ)) * 2 :=
          mul_le_mul (mul_le_mul hn h3 (norm_nonneg _) zero_le_two) hn' (norm_nonneg _)
            (mul_nonneg zero_le_two hd0)
      _ = 4 * H * dist y y' ^ (β : ℝ) := by ring
  refine ⟨χ, hopen, hbij, hleft, hright, hχC, ?_, hLip, ?_, ?_, ?_, ?_, ?_, hB, ?_⟩
  · intro y hy
    have h := hLip.dist_le_mul y hy 0 h0U
    rw [hΨ0, dist_zero_right, dist_zero_right, Real.coe_toNNReal _ hL₀] at h
    have hy' : ‖y‖ ≤ s := le_of_lt (mem_ball_zero_iff.mp hy)
    calc ‖Ψ y‖ ≤ L₀ * ‖y‖ := h
      _ ≤ L₀ * s := mul_le_mul_of_nonneg_left hy' hL₀
  · refine LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hx'
    rw [hleft y hy, hleft y' hy', dist_eq_norm, dist_eq_norm]
    have h := hexp y hy y' hy'
    push_cast
    exact h
  · intro x hx
    exact le_of_lt (mem_ball_zero_iff.mp (hmemU x hx))
  · rintro x ⟨y, hy, rfl⟩
    obtain ⟨e, he, hχ, hn⟩ := heq y hy
    rw [hχ]
    exact hn
  · rintro x ⟨y, hy, rfl⟩ x' ⟨y', hy', rfl⟩
    have h1 := hB y hy y' hy'
    have h2 : dist y y' ≤ 2 * dist (Ψ y) (Ψ y') := by
      rw [dist_eq_norm, dist_eq_norm]
      exact hexp y hy y' hy'
    have h3 : dist y y' ^ (β : ℝ) ≤ 2 * dist (Ψ y) (Ψ y') ^ (β : ℝ) :=
      (Real.rpow_le_rpow dist_nonneg h2 β.coe_nonneg).trans
        (gt836_chart_two_rpow_le hβ1 dist_nonneg)
    calc _ ≤ 4 * H * dist y y' ^ (β : ℝ) := h1
      _ ≤ 4 * H * (2 * dist (Ψ y) (Ψ y') ^ (β : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) hH)
      _ = 8 * H * dist (Ψ y) (Ψ y') ^ (β : ℝ) := by ring
  · intro y hy v
    obtain ⟨e, he, hχ, hn⟩ := heq y hy
    rw [hχ, ← he]
    exact ⟨by simp, by simp⟩
  · intro y hy
    obtain ⟨e, he, hχ, hn⟩ := heq y hy
    have h := gt836_chart_det_lower e two_pos hn
    rwa [he] at h

end PaperFormalization.Internal

end
