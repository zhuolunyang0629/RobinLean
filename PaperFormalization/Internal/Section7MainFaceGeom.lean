module

public import PaperFormalization.Internal.Section7MainPathLift

/-! # Theorem 1.2 (Section 7): FACE7 geometry (Section7MainFaceGeom)

FACE7 support: the face point `(t, ±(ε/2 + h(|t|)))` of `Dᵢ` (the point of FACE7's datum `gᵢ`) lies in the closure
of `Dᵢ` for `|t| ≤ 1`, and its inward shift by `±δ eₙ`, `δ ∈ (0, 1/2)`, lies in `Dᵢ` for `|t| < 1/2`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology

namespace PaperFormalization.Internal

/-- The height `±(ε/2 + h(r))` of the face of `Dᵢ` (FACE7's datum point, `r = |t|`). -/
noncomputable abbrev section7FaceZ (ε : ℝ) (i : Fin 2) (r : ℝ) : ℝ :=
  (if i = 0 then ε / 2 else -ε / 2) + (if i = 0 then t7hgr r else -t7hgr r)

/-- The inward shift `±δ` of the face of `Dᵢ`. -/
abbrev section7FaceS (i : Fin 2) (δ : ℝ) : ℝ := if i = 0 then δ else -δ

/-- `h(r) = 1 − √(1 − r²)` satisfies `0 ≤ h(r) ≤ r²` on `[0, 1]`. -/
theorem section7_face_hgr_bounds {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ t7hgr r ∧ t7hgr r ≤ r ^ 2 := by
  have h0 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hS := Real.sq_sqrt h0
  have hS0 := Real.sqrt_nonneg (1 - r ^ 2)
  have hS1 : Real.sqrt (1 - r ^ 2) ≤ 1 := by nlinarith
  simp only [t7hgr]
  constructor
  · linarith
  · nlinarith [mul_nonneg hS0 (sub_nonneg.2 hS1)]

theorem section7_face_hgr_zero : t7hgr 0 = 0 := by
  simp [t7hgr]

/-- Squared distance of the shifted face point from the centre of `Dᵢ`. -/
theorem section7_face_dist_sq {n : ℕ} (hn : 2 ≤ n) (ε δ : ℝ) (i : Fin 2)
    (t : EuclideanSpace ℝ (Fin (n - 1))) (ht : ‖t‖ ≤ 1) :
    ‖t7Lift n t (section7FaceZ ε i ‖t‖ + section7FaceS i δ) -
        (if i = 0 then 1 + ε / 2 else -(1 + ε / 2)) • t7eN n hn‖ ^ 2 =
      1 - δ * (2 * Real.sqrt (1 - ‖t‖ ^ 2) - δ) := by
  rw [section7_lift_sub_norm_sq hn]
  have hS := Real.sq_sqrt (show 0 ≤ 1 - ‖t‖ ^ 2 by nlinarith [norm_nonneg t])
  by_cases hi : i = 0
  · simp only [section7FaceZ, section7FaceS, hi, ↓reduceIte, t7hgr]
    linear_combination hS
  · simp only [section7FaceZ, section7FaceS, hi, ↓reduceIte, t7hgr]
    linear_combination hS

/-- The inward shift of the face point lies in `Dᵢ`. -/
theorem section7_face_shift_mem {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) (i : Fin 2) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1 / 2) {t : EuclideanSpace ℝ (Fin (n - 1))} (ht : ‖t‖ < 1 / 2) :
    t7Lift n t (section7FaceZ ε i ‖t‖ + section7FaceS i δ) ∈
      (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) := by
  have hd := section7_face_dist_sq hn ε δ i t (by linarith)
  have hnt := norm_nonneg t
  have h0 : 0 ≤ 1 - ‖t‖ ^ 2 := by nlinarith
  have hS := Real.sq_sqrt h0
  have hS0 := Real.sqrt_nonneg (1 - ‖t‖ ^ 2)
  have hS1 : 1 / 2 ≤ Real.sqrt (1 - ‖t‖ ^ 2) := by nlinarith
  have key : ∀ a : ℝ, 0 ≤ a → a ^ 2 = 1 - δ * (2 * Real.sqrt (1 - ‖t‖ ^ 2) - δ) → a < 1 := by
    intro a ha h
    nlinarith
  show dist _ _ < 1
  rw [dist_eq_norm]
  exact key _ (norm_nonneg _) hd

/-- The face point lies in the closure of `Dᵢ`. -/
theorem section7_face_mem_closure {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) (i : Fin 2)
    {t : EuclideanSpace ℝ (Fin (n - 1))} (ht : ‖t‖ ≤ 1) :
    t7Lift n t (section7FaceZ ε i ‖t‖) ∈ closure (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) := by
  have hd := section7_face_dist_sq hn ε 0 i t ht
  have hs : section7FaceS i 0 = 0 := by simp [section7FaceS]
  rw [hs, add_zero, zero_mul, sub_zero] at hd
  have key : ∀ a : ℝ, 0 ≤ a → a ^ 2 = 1 → a ≤ 1 := by
    intro a ha h
    nlinarith
  show _ ∈ closure (Metric.ball _ 1)
  rw [closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_eq_norm]
  exact key _ (norm_nonneg _) hd

/-- The face point is the limit of its inward shifts: `|(shift) − (face)| = δ`. -/
theorem section7_face_shift_dist {n : ℕ} (hn : 2 ≤ n) (ε δ : ℝ) (i : Fin 2) (hδ : 0 ≤ δ)
    (t : EuclideanSpace ℝ (Fin (n - 1))) :
    dist (t7Lift n t (section7FaceZ ε i ‖t‖ + section7FaceS i δ)) (t7Lift n t (section7FaceZ ε i ‖t‖)) =
      δ := by
  rw [dist_eq_norm, section7_lift_sub, sub_self, add_sub_cancel_left, section7_lift_norm0 hn]
  by_cases hi : i = 0
  · simp only [section7FaceS, hi, ↓reduceIte, abs_of_nonneg hδ]
  · simp only [section7FaceS, hi, ↓reduceIte, abs_neg, abs_of_nonneg hδ]

end PaperFormalization.Internal

end
