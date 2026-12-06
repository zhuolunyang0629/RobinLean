module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sphere estimates and orthonormal coordinates

Reflection sends the standard vertical unit vector to any prescribed unit axis.
The resulting coordinate bounds include the one-dimensional horizontal case.
-/

set_option autoImplicit false

public section

open scoped NNReal InnerProductSpace
namespace PaperFormalization.Internal

theorem gap_norm_sq_diff_bound {E : Type*} [NormedAddCommGroup E]
    (p q : E) (M : ℝ) (hp : ‖p‖ ≤ M) (hq : ‖q‖ ≤ M) :
    |‖p‖ ^ 2 - ‖q‖ ^ 2| ≤ (2 * M) * ‖p - q‖ := by
  calc
    |‖p‖ ^ 2 - ‖q‖ ^ 2| = |‖p‖ - ‖q‖| * (‖p‖ + ‖q‖) := by
      rw [← abs_of_nonneg (add_nonneg (norm_nonneg p) (norm_nonneg q)), ← abs_mul]
      congr 1
      ring
    _ ≤ ‖p - q‖ * (2 * M) := mul_le_mul (abs_norm_sub_norm_le p q)
      (by linarith only [hp, hq]) (by positivity) (by positivity)
    _ = _ := mul_comm _ _

theorem gap_sphere_decrease {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w p q : E) (d : ℝ) (hd : 0 ≤ d)
    (hp : ‖p - w‖ ≤ ‖w‖ / 2) (hq : ‖q - w‖ ≤ ‖w‖ / 2)
    (hdiff : q - p = -d • w) :
    ‖q‖ ^ 2 ≤ ‖p‖ ^ 2 - d * ‖w‖ ^ 2 := by
  have hi (u : E) (hu : ‖u - w‖ ≤ ‖w‖ / 2) : ‖w‖ ^ 2 / 2 ≤ ⟪w, u⟫_ℝ := by
    have hh := (abs_le.mp (abs_real_inner_le_norm w (u - w))).1
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hh
    have hm := mul_le_mul_of_nonneg_left hu (norm_nonneg w)
    nlinarith only [hh, hm]
  have hsum : ‖w‖ ^ 2 ≤ ⟪w, q + p⟫_ℝ := by
    rw [inner_add_right]
    linarith only [hi p hp, hi q hq]
  have hid : ‖q‖ ^ 2 - ‖p‖ ^ 2 = ⟪q - p, q + p⟫_ℝ := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm p q]
    ring
  rw [hdiff, real_inner_smul_left] at hid
  have hm := mul_le_mul_of_nonneg_left hsum hd
  nlinarith only [hid, hm]

theorem gap_axis_frame {d : ℕ}
    (v : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (hv : ‖v‖ = 1) :
    ∃ J : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗᵢ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ),
      ∀ t : ℝ, J (WithLp.toLp 2 (0, t)) = t • v := by
  let e : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) := WithLp.toLp 2 (0, 1)
  have he : ‖e‖ = ‖v‖ := by simp [e, hv]
  let J := Submodule.reflection (ℝ ∙ (e - v))ᗮ
  have hJ : J e = v := Submodule.reflection_sub he
  refine ⟨J, fun t => ?_⟩
  have ht : WithLp.toLp 2 (0, t) = t • e := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [e]
  rw [ht, map_smul, hJ]

theorem gap_frame_norm_bound {d : ℕ}
    (J : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ‖J (WithLp.toLp 2 (y, t))‖ ≤ ‖y‖ + |t| := by
  rw [J.norm_map]
  have he : WithLp.toLp 2 (y, t) = WithLp.toLp 2 (y, 0) + WithLp.toLp 2 (0, t) := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  rw [he]
  simpa using norm_add_le (WithLp.toLp 2 (y, (0 : ℝ))) (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), t))

theorem gap_frame_horizontal_bound {d : ℕ}
    (J : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    (y z : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ‖(J (WithLp.toLp 2 (y, t))).fst - (J (WithLp.toLp 2 (z, t))).fst‖ ≤ ‖y - z‖ ∧
    |(J (WithLp.toLp 2 (y, t))).snd - (J (WithLp.toLp 2 (z, t))).snd| ≤ ‖y - z‖ := by
  have he : J (WithLp.toLp 2 (y, t)) - J (WithLp.toLp 2 (z, t)) =
      J (WithLp.toLp 2 (y - z, 0)) := by
    rw [← map_sub]
    congr 1
    apply WithLp.ofLp_injective 2
    ext <;> simp
  have hf := WithLp.norm_fst_le _ (J (WithLp.toLp 2 (y, t)) - J (WithLp.toLp 2 (z, t)))
  have hs := WithLp.norm_snd_le _ (J (WithLp.toLp 2 (y, t)) - J (WithLp.toLp 2 (z, t)))
  have hn : ‖J (WithLp.toLp 2 (y, t)) - J (WithLp.toLp 2 (z, t))‖ = ‖y - z‖ := by
    rw [he, J.norm_map, WithLp.norm_toLp_fst]
  rw [hn] at hf hs
  simpa only [WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs] using And.intro hf hs

theorem gap_frame_vertical_difference {d : ℕ}
    (v : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    (J : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    (hJ : ∀ t : ℝ, J (WithLp.toLp 2 (0, t)) = t • v)
    (y : EuclideanSpace ℝ (Fin d)) (u t : ℝ) :
    J (WithLp.toLp 2 (y, t)) - J (WithLp.toLp 2 (y, u)) = (t - u) • v := by
  rw [← map_sub, ← hJ]
  congr 1
  apply WithLp.ofLp_injective 2
  ext <;> simp

end PaperFormalization.Internal
