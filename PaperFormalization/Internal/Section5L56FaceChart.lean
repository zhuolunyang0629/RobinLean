module

public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Internal.Section5UHVerticalAffineLip
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Lemma 5.6: the face chart `t ↦ a + Q.symm (t, c + f t)`

Its derivative, the bounds `‖Dp t‖ ≤ 1 + M`, `‖Dp t - Dp t'‖ ≤ M ‖t - t'‖` and the Lipschitz bound of the chart on
`ball 0 R`, plus two elementary `rpow` inequalities. -/

set_option autoImplicit false

public section

open Filter
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section4

/-- `‖Q.symm (w, y)‖ ≤ ‖w‖ + |y|` for a linear isometry `Q` onto the `L²` product. -/
theorem section5_l56_norm_chart_le {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (w : EuclideanSpace ℝ (Fin (n - 1))) (y : ℝ) :
    ‖Q.symm (WithLp.toLp 2 (w, y))‖ ≤ ‖w‖ + |y| := by
  rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    Real.norm_eq_abs]
  have h0 : 0 ≤ ‖w‖ + |y| := by positivity
  calc √(‖w‖ ^ 2 + |y| ^ 2) ≤ √((‖w‖ + |y|) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [norm_nonneg w, abs_nonneg y])
    _ = ‖w‖ + |y| := Real.sqrt_sq h0

/-- The face chart of a `C²` graph: derivative and bounds on `ball 0 R`. -/
theorem section5_l56_face_chart_bounds {n : ℕ} {R Mh : ℝ} (hMh : 0 ≤ Mh)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (c : ℝ) (hf : section4C2Graph (n - 1) R)
    (h1 : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, ‖fderiv ℝ hf.val t‖ ≤ Mh)
    (h2 : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      ‖fderiv ℝ (fderiv ℝ hf.val) t‖ ≤ Mh) :
    ∃ Dp : EuclideanSpace ℝ (Fin (n - 1)) →
        (EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        HasFDerivAt (fun t => a + Q.symm (WithLp.toLp 2 (t, c + hf.val t))) (Dp t) t) ∧
      (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, ‖Dp t‖ ≤ 1 + Mh) ∧
      (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, ‖Dp t - Dp t'‖ ≤ Mh * ‖t - t'‖) ∧
      (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        ‖(a + Q.symm (WithLp.toLp 2 (t, c + hf.val t))) -
          (a + Q.symm (WithLp.toLp 2 (t', c + hf.val t')))‖ ≤ (1 + Mh) * ‖t - t'‖) := by
  have hlip := section5_c2_lipschitz hf h1 h2
  let Dp : EuclideanSpace ℝ (Fin (n - 1)) →
      (EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n)) := fun t =>
    (Q.symm : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
      (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm :
          EuclideanSpace ℝ (Fin (n - 1)) × ℝ →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n - 1)))).prod (fderiv ℝ hf.val t)))
  have hDp : ∀ t w, Dp t w = Q.symm (WithLp.toLp 2 (w, fderiv ℝ hf.val t w)) := fun _ _ => rfl
  refine ⟨Dp, fun t ht => ?_, fun t ht => ?_, fun t ht t' ht' => ?_, fun t ht t' ht' => ?_⟩
  · have hd : DifferentiableAt ℝ hf.val t :=
      (hf.property.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt (by norm_num)
    have k1 : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin (n - 1)) => (t, c + hf.val t))
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n - 1)))).prod (fderiv ℝ hf.val t)) t :=
      (hasFDerivAt_id t).prodMk (hd.hasFDerivAt.const_add c)
    have k2 := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.hasFDerivAt.comp
      t k1
    have k3 := (Q.symm.hasFDerivAt).comp t k2
    exact k3.const_add a
  · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun w => ?_
    rw [hDp]
    refine (section5_l56_norm_chart_le Q w _).trans ?_
    have := (fderiv ℝ hf.val t).le_opNorm w
    rw [Real.norm_eq_abs] at this
    nlinarith [h1 t ht, norm_nonneg w]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [sub_apply, hDp, hDp, ← map_sub, ← WithLp.toLp_sub, Prod.mk_sub_mk,
      sub_self]
    refine (section5_l56_norm_chart_le Q 0 _).trans ?_
    rw [norm_zero, zero_add, ← sub_apply, ← Real.norm_eq_abs]
    refine ((fderiv ℝ hf.val t - fderiv ℝ hf.val t').le_opNorm w).trans ?_
    exact mul_le_mul_of_nonneg_right (hlip t ht t' ht').2 (norm_nonneg w)
  · rw [add_sub_add_left_eq_sub, ← map_sub, ← WithLp.toLp_sub, Prod.mk_sub_mk, add_sub_add_left_eq_sub]
    refine (section5_l56_norm_chart_le Q _ _).trans ?_
    have := (hlip t ht t' ht').1
    rw [Real.norm_eq_abs] at this
    nlinarith [norm_nonneg (t - t')]

/-- `(A d)^β ≤ A d^β` for `A ≥ 1`, `β ≤ 1`, and `d ≤ (2R)^(1-β) d^β` for `0 ≤ d ≤ 2R`. -/
theorem section5_l56_rpow_aux {d A R β : ℝ} (hd : 0 ≤ d) (hdR : d ≤ 2 * R) (hA : 1 ≤ A)
    (hβ1 : β ≤ 1) :
    (A * d) ^ β ≤ A * d ^ β ∧ d ≤ (2 * R) ^ (1 - β) * d ^ β := by
  constructor
  · rw [Real.mul_rpow (by linarith) hd]
    have : A ^ β ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA hβ1
    rw [Real.rpow_one] at this
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hd _)
  · rcases eq_or_lt_of_le hd with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (Real.rpow_nonneg (hd.trans hdR) _) (Real.rpow_nonneg le_rfl _)
    · have e : d = d ^ β * d ^ (1 - β) := by
        rw [← Real.rpow_add hpos]; simp
      have h6 : d ^ (1 - β) ≤ (2 * R) ^ (1 - β) := Real.rpow_le_rpow hd hdR (by linarith)
      calc d = d ^ β * d ^ (1 - β) := e
        _ ≤ d ^ β * (2 * R) ^ (1 - β) := mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hd _)
        _ = (2 * R) ^ (1 - β) * d ^ β := mul_comm _ _

end PaperFormalization.Internal

end
