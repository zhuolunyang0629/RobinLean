module

public import PaperFormalization.Internal.GapDomainFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decrease estimates for the wall and a graph

Near a sphere point w, the squared wall constraint decreases along an inward axis.
A Lipschitz lower graph also decreases if the vertical component exceeds its
Lipschitz slope times the horizontal speed.
-/

set_option autoImplicit false

public section

open scoped NNReal InnerProductSpace
namespace PaperFormalization.Internal

theorem gap_wall_constraint_estimates {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) (R α : ℝ) (hR : 0 < R) (hw : ‖w‖ = R)
    (hα : 0 < α)
    (v : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    (hv : v.fst = -α • w)
    (J : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    (hJ : ∀ t : ℝ, J (WithLp.toLp 2 (0, t)) = t • v)
    (s : ℝ) (hsR : s ≤ R / 4) :
    let A := fun y t => ‖w + (J (WithLp.toLp 2 (y, t))).fst‖ ^ 2 - R ^ 2
    (∀ y z t, ‖y‖ < s → ‖z‖ < s → |t| ≤ s →
      |A y t - A z t| ≤ (3 * R) * ‖y - z‖) ∧
    (∀ y u t, ‖y‖ < s → |u| ≤ s → |t| ≤ s → u ≤ t →
      A y t ≤ A y u - (α * R ^ 2) * (t - u)) := by
  let p := fun y t => w + (J (WithLp.toLp 2 (y, t))).fst
  have hnear (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) (hy : ‖y‖ < s) (ht : |t| ≤ s) :
      ‖p y t - w‖ ≤ R / 2 := by
    have hh := (WithLp.norm_fst_le _ (J (WithLp.toLp 2 (y, t)))).trans (gap_frame_norm_bound J y t)
    have he : p y t - w = (J (WithLp.toLp 2 (y, t))).fst := by dsimp [p]; abel
    rw [he]
    linarith only [hh, hy, ht, hsR]
  have hbound (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) (hy : ‖y‖ < s) (ht : |t| ≤ s) :
      ‖p y t‖ ≤ 3 * R / 2 := by
    have hh := norm_add_le (p y t - w) w
    rw [sub_add_cancel, hw] at hh
    linarith only [hh, hnear y t hy ht]
  constructor
  · intro y z t hy hz ht
    have hh := gap_norm_sq_diff_bound (p y t) (p z t) (3 * R / 2)
      (hbound y t hy ht) (hbound z t hz ht)
    have hpq : ‖p y t - p z t‖ ≤ ‖y - z‖ := by
      simpa only [p, add_sub_add_left_eq_sub] using (gap_frame_horizontal_bound J y z t).1
    have hm := mul_le_mul_of_nonneg_left hpq (show 0 ≤ 3 * R by positivity)
    dsimp only
    change |(‖p y t‖ ^ 2 - R ^ 2) - (‖p z t‖ ^ 2 - R ^ 2)| ≤ _
    rw [sub_sub_sub_cancel_right]
    linarith only [hh, hm]
  · intro y u t hy hu ht hut
    have hdiff : p y t - p y u = -(α * (t - u)) • w := by
      have he := congrArg WithLp.fst (gap_frame_vertical_difference v J hJ y u t)
      simp only [WithLp.sub_fst, WithLp.smul_fst, hv] at he
      dsimp [p]
      rw [add_sub_add_left_eq_sub, he, smul_smul]
      congr 1
      ring
    have hh := gap_sphere_decrease w (p y u) (p y t) (α * (t - u))
      (mul_nonneg hα.le (sub_nonneg.mpr hut))
      (by rw [hw]; exact hnear y u hy hu)
      (by rw [hw]; exact hnear y t hy ht) hdiff
    rw [hw] at hh
    dsimp only
    change ‖p y t‖ ^ 2 - R ^ 2 ≤ ‖p y u‖ ^ 2 - R ^ 2 - α * R ^ 2 * (t - u)
    nlinarith only [hh]

theorem gap_graph_constraint_estimates {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) (R α β z : ℝ) (hw : ‖w‖ = R) (hα : 0 ≤ α)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ≥0) (hg : LipschitzWith K g)
    (v : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    (hv₁ : v.fst = -α • w) (hv₂ : v.snd = β)
    (J : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    (hJ : ∀ t : ℝ, J (WithLp.toLp 2 (0, t)) = t • v) :
    let B := fun y t => g (w + (J (WithLp.toLp 2 (y, t))).fst) - z -
      (J (WithLp.toLp 2 (y, t))).snd
    (∀ y y' t, |B y t - B y' t| ≤ ((K : ℝ) + 1) * ‖y - y'‖) ∧
    (∀ y u t, u ≤ t → B y t ≤ B y u - (β - K * α * R) * (t - u)) := by
  let p := fun y t => w + (J (WithLp.toLp 2 (y, t))).fst
  let q := fun y t => (J (WithLp.toLp 2 (y, t))).snd
  constructor
  · intro y y' t
    have hh := hg.dist_le_mul (p y t) (p y' t)
    rw [Real.dist_eq, dist_eq_norm] at hh
    have hp := (gap_frame_horizontal_bound J y y' t).1
    have hq := (gap_frame_horizontal_bound J y y' t).2
    have hpd : p y t - p y' t =
        (J (WithLp.toLp 2 (y, t))).fst - (J (WithLp.toLp 2 (y', t))).fst := by dsimp [p]; abel
    rw [hpd] at hh
    have hm := mul_le_mul_of_nonneg_left hp K.coe_nonneg
    have he : (g (p y t) - z - q y t) - (g (p y' t) - z - q y' t) =
      (g (p y t) - g (p y' t)) - (q y t - q y' t) := by ring
    dsimp only
    change |(g (p y t) - z - q y t) - (g (p y' t) - z - q y' t)| ≤ _
    rw [he]
    have ha := abs_sub (g (p y t) - g (p y' t)) (q y t - q y' t)
    change |q y t - q y' t| ≤ _ at hq
    nlinarith only [hh, hm, ha, hq]
  · intro y u t hut
    have he := gap_frame_vertical_difference v J hJ y u t
    have hp : p y t - p y u = -(α * (t - u)) • w := by
      have hh := congrArg WithLp.fst he
      simp only [WithLp.sub_fst, WithLp.smul_fst, hv₁] at hh
      dsimp [p]
      rw [add_sub_add_left_eq_sub, hh, smul_smul]
      congr 1
      ring
    have hq : q y t - q y u = (t - u) * β := by
      have hh := congrArg WithLp.snd he
      simpa only [WithLp.sub_snd, WithLp.smul_snd, hv₂, smul_eq_mul] using hh
    have hnorm : ‖p y t - p y u‖ = α * (t - u) * R := by
      rw [hp, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hα (sub_nonneg.mpr hut)), hw]
    have hh := hg.dist_le_mul (p y t) (p y u)
    rw [Real.dist_eq, dist_eq_norm, hnorm] at hh
    dsimp only
    change g (p y t) - z - q y t ≤ g (p y u) - z - q y u - _
    nlinarith only [(abs_le.mp hh).2, hq]

end PaperFormalization.Internal
