module

public import PaperFormalization.Internal.GT836NormalLiftFieldHolder
public import PaperFormalization.Internal.GT836NormalLiftSmoothing
public import PaperFormalization.Internal.GT836NormalLiftGlobal

/-! # Coordinate transfer of the C¹,β bounds to the ambient lift -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff Convolution

namespace PaperFormalization.Internal

/-- The coordinate chart `x ↦ (Px, x_j)` used by the ambient normal lift. -/
@[expose] noncomputable def gt836_normalChart (n : ℕ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
  (gt836_normalProjection n j).prod (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j)

theorem gt836_normalChart_norm_le (n : ℕ) (j : Fin n) : ‖gt836_normalChart n j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  change ‖(gt836_normalProjection n j x, x j)‖ ≤ ‖x‖
  refine norm_prod_le_iff.mpr ⟨gt836_normalProjection_norm_le n j x, ?_⟩
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j

theorem gt836_globalNormalLift_eq_comp {n : ℕ} (j : Fin n)
    (ρ H : EuclideanSpace ℝ (Fin n) → ℝ) :
    gt836_globalNormalLift j ρ H = gt836_normalJet ρ H ∘ gt836_normalChart n j := rfl

theorem gt836_globalNormalLift_fderiv_eq {n : ℕ} (j : Fin n)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ z, 0 ≤ ρ z) (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1)
    (hm : (∫ z, ρ z) = 1)
    {β K : ℝ≥0} (hβ : 0 < β)
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (hH : HolderWith K β H)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (gt836_globalNormalLift j ρ H) x =
      (fderiv ℝ (gt836_normalJet ρ H) (gt836_normalChart n j x)).comp
        (gt836_normalChart n j) := by
  rw [gt836_globalNormalLift_eq_comp,
    fderiv_comp x (gt836_normalJet_differentiable hρ hc hn hs hm hβ hH _)
      (gt836_normalChart n j).differentiableAt,
    ContinuousLinearMap.fderiv]

theorem gt836_globalNormalLift_fderiv_norm_le {n : ℕ} (j : Fin n)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ z, 0 ≤ ρ z) (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1)
    (hm : (∫ z, ρ z) = 1)
    {β K : ℝ≥0} (hβ : 0 < β)
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (hH : HolderWith K β H)
    {B : ℝ} (hB : ∀ x, |H x| ≤ B) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (gt836_globalNormalLift j ρ H) x‖ ≤ B * gt836_normalFieldMass ρ := by
  let Q := gt836_normalChart n j
  have hQ : ‖Q‖ ≤ 1 := gt836_normalChart_norm_le n j
  rw [gt836_globalNormalLift_fderiv_eq j hρ hc hn hs hm hβ hH,
    gt836_normalJet_fderiv_eq_normalField hρ hc hn hs hm hβ hH]
  calc
    ‖(gt836_normalField ρ H (Q x)).comp Q‖ ≤ ‖gt836_normalField ρ H (Q x)‖ * 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
    _ ≤ B * gt836_normalFieldMass ρ := by
      rw [mul_one]
      exact gt836_normalField_norm_le hρ hc hB _

theorem gt836_globalNormalLift_fderiv_holder_bound {n : ℕ} (j : Fin n)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ z, 0 ≤ ρ z) (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1)
    (hm : (∫ z, ρ z) = 1)
    {β K : ℝ≥0} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (hH : HolderWith K β H)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (gt836_globalNormalLift j ρ H) x -
        fderiv ℝ (gt836_globalNormalLift j ρ H) y‖ ≤
      K * (2 * gt836_normalFieldMass ρ) * ‖x - y‖ ^ (β : ℝ) := by
  let Q := gt836_normalChart n j
  have hQ : ‖Q‖ ≤ 1 := gt836_normalChart_norm_le n j
  have hm0 := gt836_normalFieldMass_nonneg ρ
  rw [gt836_globalNormalLift_fderiv_eq j hρ hc hn hs hm hβ hH,
    gt836_globalNormalLift_fderiv_eq j hρ hc hn hs hm hβ hH,
    ← ContinuousLinearMap.sub_comp]
  have hQxy : ‖Q x - Q y‖ ≤ ‖x - y‖ := by
    rw [← map_sub]
    calc
      ‖Q (x - y)‖ ≤ ‖Q‖ * ‖x - y‖ := Q.le_opNorm _
      _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right hQ (norm_nonneg _)
      _ = ‖x - y‖ := one_mul _
  calc
    ‖(fderiv ℝ (gt836_normalJet ρ H) (Q x) - fderiv ℝ (gt836_normalJet ρ H) (Q y)).comp Q‖ ≤
        ‖fderiv ℝ (gt836_normalJet ρ H) (Q x) - fderiv ℝ (gt836_normalJet ρ H) (Q y)‖ * 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
    _ ≤ K * (2 * gt836_normalFieldMass ρ) * ‖Q x - Q y‖ ^ (β : ℝ) := by
      rw [mul_one]
      exact gt836_normalJet_fderiv_holder_bound hρ hc hn hs hm hβ hβ1 hH _ _
    _ ≤ K * (2 * gt836_normalFieldMass ρ) * ‖x - y‖ ^ (β : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hQxy β.coe_nonneg)
        (mul_nonneg K.coe_nonneg (mul_nonneg zero_le_two hm0))

/-- The ambient lift is globally `C¹`. -/
theorem gt836_globalNormalLift_contDiff_one {n : ℕ} (j : Fin n)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ z, 0 ≤ ρ z) (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1)
    (hm : (∫ z, ρ z) = 1)
    {β K : ℝ≥0} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (hH : HolderWith K β H) :
    ContDiff ℝ 1 (gt836_globalNormalLift j ρ H) := by
  have hm0 := gt836_normalFieldMass_nonneg ρ
  refine contDiff_one_iff_fderiv.mpr
    ⟨gt836_globalNormalLift_differentiable j hρ hc hn hs hm hβ hH, ?_⟩
  have hb := gt836_globalNormalLift_fderiv_holder_bound j hρ hc hn hs hm hβ hβ1 hH
  let C : ℝ≥0 := K * (2 * gt836_normalFieldMass ρ).toNNReal
  have hC : (C : ℝ) = (K : ℝ) * (2 * gt836_normalFieldMass ρ) := by
    simp only [C, NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg zero_le_two hm0)]
  refine (gt836_holderWith_of_norm_le (C := C) (β := β) fun x y => ?_).continuous hβ
  rw [hC]
  exact hb x y

/-- Value bound of the ambient lift on the working ball. -/
theorem gt836_globalNormalLift_abs_le {n : ℕ} (j : Fin n)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ z, 0 ≤ ρ z) (hm : (∫ z, ρ z) = 1)
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (hHc : Continuous H)
    {B : ℝ} (hB : ∀ x, |H x| ≤ B) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) :
    |gt836_globalNormalLift j ρ H x| ≤ r * B := by
  have hb := (gt836_mollify_norm_bound hρ hc hn hm hHc
    (fun y => by simpa only [Real.norm_eq_abs] using hB y)
    |x j| (gt836_normalProjection n j x)).2
  have hcoord : |x j| ≤ r := by
    have hc0 : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    have hxnorm : ‖x‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    exact hc0.trans hxnorm.le
  calc
    |gt836_globalNormalLift j ρ H x| =
        |x j| * |gt836_mollify ρ H |x j| (gt836_normalProjection n j x)| := by
      simp only [gt836_globalNormalLift, gt836_normalJet, smul_eq_mul, abs_mul]
    _ ≤ r * B :=
      mul_le_mul hcoord (by simpa only [Real.norm_eq_abs] using hb) (abs_nonneg _) hr.le

end PaperFormalization.Internal

end
