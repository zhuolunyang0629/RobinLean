module

public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3HolderNorm

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

variable {d : ℕ}

/-- A function on the ball vanishing at `0` with Lipschitz constant `Λ` has Hölder norm (for any
exponent `θ ≤ 1`) at most `Λ (R + (2R)^(1-θ))`. -/
theorem section5_aff_holder_norm_le (R Λ : ℝ) (θ : ℝ≥0) (hR : 0 < R) (hΛ : 0 ≤ Λ) (hθ : θ ≤ 1)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf0 : f 0 = 0)
    (hlip : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, |f t - f t'| ≤ Λ * ‖t - t'‖) :
    Section3.section3HolderNorm θ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) f ≤
      ENNReal.ofReal (Λ * (R + (2 * R) ^ (1 - (θ : ℝ)))) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    Metric.mem_ball_self hR
  have hsup : Section3.section3SupNorm (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) f ≤
      ENNReal.ofReal (Λ * R) := by
    refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
    have hx := hlip x x.2 0 h0
    rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs] at *
    have hxR : ‖(x : EuclideanSpace ℝ (Fin d))‖ ≤ R := by
      have := x.2; rw [mem_ball_zero_iff] at this; exact this.le
    calc |f x| ≤ Λ * ‖(x : EuclideanSpace ℝ (Fin d))‖ := hx
      _ ≤ Λ * R := mul_le_mul_of_nonneg_left hxR hΛ
  have hsem : Section3.section3HolderSeminorm θ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) f ≤
      ENNReal.ofReal (Λ * (2 * R) ^ (1 - (θ : ℝ))) := by
    unfold Section3.section3HolderSeminorm
    set F : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) → ℝ := fun x => f x with hF
    have hL : LipschitzWith Λ.toNNReal F := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have := hlip x x.2 y y.2
      rw [Real.dist_eq, Real.coe_toNNReal _ hΛ, Subtype.dist_eq, dist_eq_norm]
      exact this
    have hH := hL.holderWith
    have hD : ∀ x y : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R),
        edist x y ≤ ((2 * R).toNNReal : ℝ≥0∞) := by
      intro x y
      rw [edist_dist]
      show ENNReal.ofReal (dist x y) ≤ ENNReal.ofReal (2 * R)
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := x.2; have h2 := y.2
      rw [mem_ball_zero_iff] at h1 h2
      rw [Subtype.dist_eq, dist_eq_norm]
      calc ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ≤ ‖(x : EuclideanSpace ℝ (Fin d))‖ + ‖(y : EuclideanSpace ℝ (Fin d))‖ :=
            norm_sub_le _ _
        _ ≤ 2 * R := by linarith only [h1, h2]
    have hH2 := HolderWith.of_le hD hH hθ
    refine (hH2.eHolderNorm_le).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    push_cast
    rw [Real.coe_toNNReal _ hΛ, Real.coe_toNNReal _ (by linarith only [hR])]
  unfold Section3.section3HolderNorm
  calc _ ≤ ENNReal.ofReal (Λ * R) + ENNReal.ofReal (Λ * (2 * R) ^ (1 - (θ : ℝ))) := add_le_add hsup hsem
    _ = _ := by
      rw [← ENNReal.ofReal_add (mul_nonneg hΛ hR.le)
        (mul_nonneg hΛ (Real.rpow_nonneg (by linarith only [hR]) _))]
      congr 1; ring

end PaperFormalization.Internal

end
