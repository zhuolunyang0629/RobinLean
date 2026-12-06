module

public import PaperFormalization.Internal.Section7MainFaceGeom
public import PaperFormalization.Internal.Section7MainFaceLimit

/-! # Theorem 1.2 (Section 7): the face estimate shifted face functions (Section7MainFaceShift)

the face estimate support: for `δ ∈ (0, 1/2)` the shifted face function `t ↦ vM((t, zᵢ(t) ± δ))` (the face of `Dᵢ` moved by
`δ` into `Dᵢ`) satisfies the first-order Taylor bound `5 L |t|^{1+β}` at `0` with the linear part
`x ↦ DvM(pδ)(x, 0)` (`pδ` the shifted point over `0`), and it converges pointwise to the face datum as `δ → 0`
(continuity of `vM` on the closure of `Dᵢ`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology

namespace PaperFormalization.Internal

/-- `|w| ≤ |t|²` for the height increment `w = zᵢ(|t|) − zᵢ(0)` of the face. -/
theorem section7_face_height_incr {ε : ℝ} {i : Fin 2} {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (s : ℝ) :
    |section7FaceZ ε i r + s - (section7FaceZ ε i 0 + s)| ≤ r ^ 2 := by
  have hhb := section7_face_hgr_bounds hr hr1
  have h0 := section7_face_hgr_zero
  by_cases hi : i = 0
  · have e : section7FaceZ ε i r + s - (section7FaceZ ε i 0 + s) = t7hgr r := by
      simp only [section7FaceZ, hi, ↓reduceIte, h0]; ring
    rw [e, abs_of_nonneg hhb.1]; exact hhb.2
  · have e : section7FaceZ ε i r + s - (section7FaceZ ε i 0 + s) = -t7hgr r := by
      simp only [section7FaceZ, hi, ↓reduceIte, h0]; ring
    rw [e, abs_neg, abs_of_nonneg hhb.1]; exact hhb.2

/-- Real-number bookkeeping of the shifted Taylor bound. -/
theorem section7_face_shift_arith {L β a X T W : ℝ} (hL : 0 ≤ L) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hX : 0 ≤ X) (hXa : X ≤ 2 * a)
    (hT : T ≤ L * X ^ β * X) (hW : W ≤ L * a ^ 2) :
    T + W ≤ 5 * L * a ^ (1 + β) := by
  have hXb : X ^ β ≤ 2 * a ^ β := by
    calc X ^ β ≤ (2 * a) ^ β := Real.rpow_le_rpow hX hXa hβ0
      _ = 2 ^ β * a ^ β := Real.mul_rpow (by norm_num) ha
      _ ≤ 2 * a ^ β := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ha _)
        calc (2 : ℝ) ^ β ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
          _ = 2 := Real.rpow_one 2
  have hab : a ≤ a ^ β := by
    calc a = a ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ a ^ β := Real.rpow_le_rpow_of_exponent_ge' ha ha1 hβ0 hβ1
  have hpow : a ^ (1 + β) = a * a ^ β := by
    rw [Real.rpow_add' ha (by linarith), Real.rpow_one]
  have hXβ0 := Real.rpow_nonneg hX β
  have haβ0 := Real.rpow_nonneg ha β
  have e1 : X ^ β * X ≤ (2 * a ^ β) * (2 * a) := mul_le_mul hXb hXa hX (by positivity)
  have e2 : L * (X ^ β * X) ≤ L * ((2 * a ^ β) * (2 * a)) := mul_le_mul_of_nonneg_left e1 hL
  have e3 : a * a ≤ a * a ^ β := mul_le_mul_of_nonneg_left hab ha
  have e4 : L * (a * a) ≤ L * (a * a ^ β) := mul_le_mul_of_nonneg_left e3 hL
  rw [hpow]
  linarith

/-- Taylor bound of the shifted face function at `0`. -/
theorem section7_face_shift_taylor {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} {i : Fin 2}
    {vM : EuclideanSpace ℝ (Fin n) → ℝ} {β L : ℝ} (hL : 0 ≤ L) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hdiff : ∀ x ∈ (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))), DifferentiableAt ℝ vM x)
    (hsup : ∀ x ∈ (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ vM x‖ ≤ L)
    (hhol : ∀ x ∈ (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))),
        ‖fderiv ℝ vM x - fderiv ℝ vM y‖ ≤ L * ‖x - y‖ ^ β)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2) {t : EuclideanSpace ℝ (Fin (n - 1))} (ht : ‖t‖ < 1 / 2) :
    |vM (t7Lift n t (section7FaceZ ε i ‖t‖ + section7FaceS i δ)) -
        vM (t7Lift n 0 (section7FaceZ ε i ‖(0 : EuclideanSpace ℝ (Fin (n - 1)))‖ + section7FaceS i δ)) -
        fderiv ℝ vM (t7Lift n 0 (section7FaceZ ε i ‖(0 : EuclideanSpace ℝ (Fin (n - 1)))‖ +
          section7FaceS i δ)) (t7Lift n t 0)| ≤ 5 * L * ‖t‖ ^ (1 + β) := by
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin (n - 1)))‖ < 1 / 2 := by rw [norm_zero]; norm_num
  have hp := section7_face_shift_mem hn ε i hδ hδ1 h0
  have hq := section7_face_shift_mem hn ε i hδ hδ1 ht
  set p := t7Lift n 0 (section7FaceZ ε i ‖(0 : EuclideanSpace ℝ (Fin (n - 1)))‖ + section7FaceS i δ)
    with hpdef
  set q := t7Lift n t (section7FaceZ ε i ‖t‖ + section7FaceS i δ) with hqdef
  set w : ℝ := section7FaceZ ε i ‖t‖ + section7FaceS i δ -
    (section7FaceZ ε i ‖(0 : EuclideanSpace ℝ (Fin (n - 1)))‖ + section7FaceS i δ) with hwdef
  have hT := section7_face_taylor_convex (convex_ball _ _) hdiff hL hβ0 hhol hp hq
  have hqp : q - p = t7Lift n t w := by
    rw [hqdef, hpdef, section7_lift_sub, sub_zero]
  have hqp' : q - p = t7Lift n t 0 + t7Lift n 0 w := by
    rw [hqp, section7_lift_add, add_zero, zero_add]
  have hnt := norm_nonneg t
  have hw : |w| ≤ ‖t‖ ^ 2 := by
    rw [hwdef, norm_zero]
    exact section7_face_height_incr hnt (by linarith) _
  have hlin : |fderiv ℝ vM p (t7Lift n 0 w)| ≤ L * ‖t‖ ^ 2 := by
    have h1 := (fderiv ℝ vM p).le_opNorm (t7Lift n 0 w)
    rw [Real.norm_eq_abs, section7_lift_norm0 hn] at h1
    exact h1.trans (mul_le_mul (hsup p hp) hw (abs_nonneg _) hL)
  have hX : ‖q - p‖ ≤ 2 * ‖t‖ := by
    have hsq : ‖q - p‖ ^ 2 = ‖t‖ ^ 2 + w ^ 2 := by rw [hqp, section7_lift_norm_sq hn]
    have hw2 : w ^ 2 ≤ ‖t‖ ^ 2 := by
      have h1 := mul_le_mul hw hw (abs_nonneg _) (by positivity)
      rw [abs_mul_abs_self w] at h1
      have h2 : ‖t‖ ^ 2 * ‖t‖ ^ 2 ≤ ‖t‖ ^ 2 :=
        mul_le_of_le_one_right (by positivity) (by nlinarith)
      nlinarith
    nlinarith [norm_nonneg (q - p)]
  have hsplit : vM q - vM p - fderiv ℝ vM p (t7Lift n t 0) =
      (vM q - vM p - fderiv ℝ vM p (q - p)) + fderiv ℝ vM p (t7Lift n 0 w) := by
    rw [hqp', map_add]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  exact section7_face_shift_arith hL hβ0 hβ1 hnt (by linarith) (norm_nonneg _) hX hT hlin

/-- Pointwise convergence of the shifted face function as `δ → 0`. -/
theorem section7_face_shift_tendsto {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} {i : Fin 2}
    {vM : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn vM (closure (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n)))))
    {t : EuclideanSpace ℝ (Fin (n - 1))} (ht : ‖t‖ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ →
      |vM (t7Lift n t (section7FaceZ ε i ‖t‖ + section7FaceS i δ)) -
        vM (t7Lift n t (section7FaceZ ε i ‖t‖))| ≤ η := by
  have hx₀ := section7_face_mem_closure hn ε i (t := t) (by linarith)
  have hc := Metric.continuousWithinAt_iff.1 (hcont _ hx₀) η hη
  refine ⟨min hc.choose (1 / 2), lt_min hc.choose_spec.1 (by norm_num), fun δ hδ hδ1 => ?_⟩
  have hmem := subset_closure
    (section7_face_shift_mem hn ε i hδ (lt_of_lt_of_le hδ1 (min_le_right _ _)) ht)
  have hd : dist (t7Lift n t (section7FaceZ ε i ‖t‖ + section7FaceS i δ))
      (t7Lift n t (section7FaceZ ε i ‖t‖)) < hc.choose := by
    rw [section7_face_shift_dist hn ε δ i hδ.le t]
    exact lt_of_lt_of_le hδ1 (min_le_left _ _)
  have h := hc.choose_spec.2 hmem hd
  rw [Real.dist_eq] at h
  exact h.le

end PaperFormalization.Internal

end
