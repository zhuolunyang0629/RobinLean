module

public import PaperFormalization.Internal.Section7MainFaceShift
public import PaperFormalization.Internal.GT836ConormalChartBasic

/-! # Theorem 1.2 (Section 7): FACE7 per-face facts (Section7MainFaceOne)

FACE7 support, one inclusion `Dᵢ` at a time: the `C^{1,β}` data of `vM` on `Dᵢ` in real form, `gᵢ(0) = 0` and
`∂₁gᵢ(0) ≥ 1/(1+kᵢγ)` from SIGN's pointwise bounds on `closure Dᵢ`, and the derivative and Taylor bounds of `gᵢ`
(limit `δ → 0` of the inward-shifted face functions). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

/-- The `C^{1,β}` hypotheses of FACE7 on an open set, in real form. -/
theorem section7_face_data {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {vM : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ≥0} {L : ℝ} (hL : 0 ≤ L) (hC1 : ContDiffOn ℝ 1 vM S)
    (hnorm : Section3.section3SupNorm S (fderiv ℝ vM) +
      Section3.section3HolderSeminorm β S (fderiv ℝ vM) ≤ ENNReal.ofReal L) :
    (∀ x ∈ S, DifferentiableAt ℝ vM x) ∧ (∀ x ∈ S, ‖fderiv ℝ vM x‖ ≤ L) ∧
      (∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ vM x - fderiv ℝ vM y‖ ≤ L * ‖x - y‖ ^ (β : ℝ)) := by
  refine ⟨fun x hx => (hC1.differentiableOn one_ne_zero).differentiableAt (hS.mem_nhds hx), ?_, ?_⟩
  · have h1 : Section3.section3SupNorm S (fderiv ℝ vM) ≤ ENNReal.ofReal L := le_self_add.trans hnorm
    unfold Section3.section3SupNorm at h1
    exact gt836_chart_le_of_iSup_le (g := fun x => ‖fderiv ℝ vM x‖) hL h1
  · have h2 : Section3.section3HolderSeminorm β S (fderiv ℝ vM) ≤ ENNReal.ofReal L :=
      le_add_self.trans hnorm
    unfold Section3.section3HolderSeminorm at h2
    intro x hx y hy
    have h := gt836_chart_dist_le_of_eHolderNorm_le hL h2 x hx y hy
    rwa [dist_eq_norm, dist_eq_norm] at h

/-- `gᵢ(0) = 0` from SIGN (the face point over `0` has `x₁ = 0`). -/
theorem section7_face_g_zero {n : ℕ} (hn : 2 ≤ n) {ε c : ℝ} {i : Fin 2}
    {vM : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsign : ∀ x ∈ closure (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))),
      (0 ≤ x (t7i1 n hn) → x (t7i1 n hn) / c ≤ vM x) ∧ (x (t7i1 n hn) ≤ 0 → vM x ≤ x (t7i1 n hn) / c))
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hg : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 / 2),
      g t = vM (t7Lift n t (section7FaceZ ε i ‖t‖))) :
    g 0 = 0 := by
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin (n - 1)))‖ ≤ 1 := by rw [norm_zero]; norm_num
  have hx := section7_face_mem_closure hn ε i h0
  have h1 : t7Lift n 0 (section7FaceZ ε i ‖(0 : EuclideanSpace ℝ (Fin (n - 1)))‖) (t7i1 n hn) = 0 := by
    rw [section7_lift_apply_i1 hn]; rfl
  have hs := hsign _ hx
  rw [h1, zero_div] at hs
  rw [hg 0 (Metric.mem_ball_self (by norm_num))]
  linarith [hs.1 le_rfl, hs.2 le_rfl]

/-- `∂₁gᵢ(0) ≥ 1/c` from SIGN's lower bound `vM ≥ x₁/c` on `closure Dᵢ ∩ {x₁ ≥ 0}`. -/
theorem section7_face_deriv_lower {n : ℕ} (hn : 2 ≤ n) {ε c : ℝ} {i : Fin 2}
    {vM : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsign : ∀ x ∈ closure (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))),
      0 ≤ x (t7i1 n hn) → x (t7i1 n hn) / c ≤ vM x)
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hg : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 / 2),
      g t = vM (t7Lift n t (section7FaceZ ε i ‖t‖)))
    (hg0 : g 0 = 0) (hgd : DifferentiableAt ℝ g 0) :
    1 / c ≤ fderiv ℝ g 0 (EuclideanSpace.single (t7j1 n hn) (1 : ℝ)) := by
  set e1 : EuclideanSpace ℝ (Fin (n - 1)) := EuclideanSpace.single (t7j1 n hn) (1 : ℝ) with he1def
  have he1 : ‖e1‖ = 1 := by rw [he1def, PiLp.norm_single, norm_one]
  refine section7_face_le_of_forall_pos fun θ hθ => ?_
  have hr := section7_face_littleO hgd hθ
  set s : ℝ := min (hr.choose / 2) (1 / 4) with hsdef
  have hρ := hr.choose_spec.1
  have hs0 : 0 < s := lt_min (by positivity) (by norm_num)
  have hsρ : s ≤ hr.choose / 2 := min_le_left _ _
  have hs4 : s ≤ 1 / 4 := min_le_right _ _
  have hns : ‖s • e1‖ = s := by rw [norm_smul, he1, mul_one, Real.norm_eq_abs, abs_of_pos hs0]
  have hball : s • e1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 / 2) := by
    rw [mem_ball_zero_iff, hns]; linarith
  have hx := section7_face_mem_closure hn ε i (t := s • e1) (by rw [hns]; linarith)
  have hx1 : t7Lift n (s • e1) (section7FaceZ ε i ‖s • e1‖) (t7i1 n hn) = s := by
    rw [section7_lift_apply_i1 hn, he1def]; simp
  have hlow := hsign _ hx (by rw [hx1]; exact hs0.le)
  rw [hx1, ← hg _ hball, div_eq_mul_one_div] at hlow
  have hrem := abs_le.mp (hr.choose_spec.2 (s • e1) (by rw [hns]; linarith))
  rw [hg0, map_smul, smul_eq_mul, hns] at hrem
  have key : s * (1 / c - θ) ≤ s * fderiv ℝ g 0 e1 := by nlinarith
  have := le_of_mul_le_mul_left key hs0
  linarith

end PaperFormalization.Internal

end
