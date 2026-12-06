module

public import PaperFormalization.Internal.NormCharacterization
public import PaperFormalization.Internal.Section5TaylorHolder
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Graph and gradient estimates for the affine forcing bounds (Section 5, N06)

Pointwise bounds at the origin jet: for a `C²,σ` graph with `h(0)=0`, `∇h(0)=0` the gradient and
value are controlled by the `C²,σ` norm; the normal factor `√(1+|∇h|²)-1` is quadratic; the
Taylor–Hölder bound of a `C¹,β` function is repackaged with a `k`-explicit constant. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

theorem section5_af_hess_le {d : ℕ} {R : ℝ} (σ : ℝ≥0) (h : section4C2Graph d R) {M : ℝ}
    (hM : 0 ≤ M) (hn : section4C2HolderNorm σ h = ENNReal.ofReal M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    ‖fderiv ℝ (fderiv ℝ h.val) x‖ ≤ M :=
  (section3SupNorm_le_iff _ _ M hM).1 ((section4C2HolderNorm_third_le σ h).trans hn.le) x hx

theorem section5_af_grad_le {d : ℕ} {R : ℝ} (σ : ℝ≥0) (h : section4C2Graph d R) {M : ℝ}
    (hM : 0 ≤ M) (hn : section4C2HolderNorm σ h = ENNReal.ofReal M)
    (h0 : HasFDerivAt h.val (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    ‖fderiv ℝ h.val x‖ ≤ M * ‖x‖ := by
  have hdiff : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      DifferentiableAt ℝ (fderiv ℝ h.val) z := by
    intro z hz
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ h.val) (Metric.ball 0 R) :=
      h.property.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
    exact (h1.differentiableOn (by norm_num)).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hR : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg x) (mem_ball_zero_iff.1 hx))
  have hb : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖fderiv ℝ (fderiv ℝ h.val) z‖ ≤ M := fun z hz => section5_af_hess_le σ h hM hn hz
  have := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hb (convex_ball _ _) hR hx
  rwa [h0.fderiv, sub_zero, sub_zero] at this

theorem section5_af_val_le {d : ℕ} {R : ℝ} (σ : ℝ≥0) (h : section4C2Graph d R) {M : ℝ}
    (hM : 0 ≤ M) (hn : section4C2HolderNorm σ h = ENNReal.ofReal M)
    (h0 : HasFDerivAt h.val (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0) (hh0 : h.val 0 = 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    |h.val x| ≤ M * ‖x‖ ^ 2 := by
  have hxR : ‖x‖ < R := mem_ball_zero_iff.1 hx
  have hdiff : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖x‖,
      DifferentiableAt ℝ h.val z := by
    intro z hz
    have hzR : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
      mem_ball_zero_iff.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hz) hxR)
    exact ((h.property.contDiffAt (Metric.isOpen_ball.mem_nhds hzR)).differentiableAt
      (by norm_num))
  have hb : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖x‖,
      ‖fderiv ℝ h.val z‖ ≤ M * ‖x‖ := by
    intro z hz
    have hz' := mem_closedBall_zero_iff.1 hz
    have hzR : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
      mem_ball_zero_iff.2 (lt_of_le_of_lt hz' hxR)
    exact (section5_af_grad_le σ h hM hn h0 hzR).trans (mul_le_mul_of_nonneg_left hz' hM)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hb (convex_closedBall _ _)
    (Metric.mem_closedBall_self (norm_nonneg x)) (mem_closedBall_zero_iff.2 le_rfl)
  rw [hh0, sub_zero, sub_zero, Real.norm_eq_abs] at this
  calc |h.val x| ≤ M * ‖x‖ * ‖x‖ := this
    _ = M * ‖x‖ ^ 2 := by ring

theorem section5_af_scale_bounds (y : ℝ) :
    1 ≤ Real.sqrt (1 + y ^ 2) ∧ Real.sqrt (1 + y ^ 2) - 1 ≤ y ^ 2 / 2 := by
  constructor
  · exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg y])
  · have : Real.sqrt (1 + y ^ 2) ≤ 1 + y ^ 2 / 2 :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (y ^ 2)]⟩
    linarith

theorem section5_af_inner_gradient {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x t : EuclideanSpace ℝ (Fin d)) : inner ℝ (gradient g x) t = fderiv ℝ g x t := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

theorem section5_af_pow_le {P R a b : ℝ} (hP : 0 ≤ P) (hPR : P ≤ R) (ha : 0 ≤ a) (hab : a ≤ b) :
    P ^ b ≤ R ^ (b - a) * P ^ a := by
  have h1 : P ^ b = P ^ (b - a) * P ^ a := by
    rw [← Real.rpow_add_of_nonneg hP (sub_nonneg.2 hab) ha]; ring_nf
  rw [h1]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hP hPR (sub_nonneg.2 hab)) (Real.rpow_nonneg hP _)



theorem section5_af_g_jet {d : ℕ} {R K k : ℝ} (β : ℝ≥0) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hR : 0 < R) (hK : 0 ≤ K) (hk : 0 < k) (hc : ContDiffOn ℝ 1 g (Metric.ball 0 R))
    (hb : section3SupNorm (Metric.ball 0 R) (fderiv ℝ g) +
      section3HolderSeminorm β (Metric.ball 0 R) (fderiv ℝ g) ≤ ENNReal.ofReal (K / k)) :
    ‖fderiv ℝ g 0‖ ≤ K / k ∧
      (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        |g t - g 0 - fderiv ℝ g 0 t| ≤ K / k * ‖t‖ ^ (1 + (β : ℝ))) ∧
      ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        |g t - g 0| ≤ K / k * (1 + R ^ (β : ℝ)) * ‖t‖ := by
  have hKk : 0 ≤ K / k := div_nonneg hK hk.le
  have hD : ‖fderiv ℝ g 0‖ ≤ K / k :=
    (section3SupNorm_le_iff _ _ _ hKk).1 (le_self_add.trans hb) 0 (Metric.mem_ball_self hR)
  have hT : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      |g t - g 0 - fderiv ℝ g 0 t| ≤ K / k * ‖t‖ ^ (1 + (β : ℝ)) := fun t ht =>
    section5_taylor_holder d R (K / k) β g hR hKk hc (le_add_self.trans hb) t ht
  refine ⟨hD, hT, fun t ht => ?_⟩
  have htR : ‖t‖ ≤ R := (mem_ball_zero_iff.1 ht).le
  have hpow : ‖t‖ ^ (1 + (β : ℝ)) ≤ R ^ (β : ℝ) * ‖t‖ := by
    have := section5_af_pow_le (P := ‖t‖) (R := R) (a := 1) (b := 1 + (β : ℝ))
      (norm_nonneg t) htR zero_le_one (by simp)
    rwa [Real.rpow_one, show 1 + (β : ℝ) - 1 = (β : ℝ) by ring] at this
  have hlin : |fderiv ℝ g 0 t| ≤ K / k * ‖t‖ := by
    have h1 : |fderiv ℝ g 0 t| ≤ ‖fderiv ℝ g 0‖ * ‖t‖ := by
      simpa [Real.norm_eq_abs] using (fderiv ℝ g 0).le_opNorm t
    exact h1.trans (mul_le_mul_of_nonneg_right hD (norm_nonneg t))
  have h2 : |g t - g 0| ≤ |g t - g 0 - fderiv ℝ g 0 t| + |fderiv ℝ g 0 t| := by
    simpa using abs_add_le (g t - g 0 - fderiv ℝ g 0 t) (fderiv ℝ g 0 t)
  have h3 := hT t ht
  have h4 := mul_le_mul_of_nonneg_left hpow hKk
  nlinarith

end PaperFormalization.Internal

end
