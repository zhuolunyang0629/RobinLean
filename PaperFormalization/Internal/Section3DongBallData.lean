module

public import PaperFormalization.Internal.Section3DongBallTransfer
public import PaperFormalization.Internal.Section3DongBallSup
public import PaperFormalization.Internal.Section3DongBallPullback

/-! # The pulled-back coefficients for the ball form of Dong 2.7

Section 3 Dong ball transport, helper: the coefficients `T⁻¹ A T` (entries), `ρ T⁻¹ B`, `ρ² c` on the unit ball
and the verification of each hypothesis of the Dong proposition for them. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)

section Data

variable {d : ℕ} (P : 𝔼 (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (𝔼 (d + 1 - 1) × ℝ)) (z₀ : 𝔼 (d + 1)) (ρ : ℝ)

/-- Pulled-back entry matrix `y ↦ entries of T⁻¹ A(chart y) T`. -/
noncomputable def section3DongBallMatOf (A : 𝔼 (d + 1) → (𝔼 (d + 1) →L[ℝ] 𝔼 (d + 1))) :
    𝔼 (d + 1) → EuclideanSpace ℝ (Fin (d + 1) × Fin (d + 1)) :=
  fun y => section3DongBallConjMatrix (section3DongBallRotation P)
    (A (section3DongBallChart (section3DongBallRotation P) z₀ ρ y))

/-- Pulled-back vector field `y ↦ ρ • T⁻¹ B(chart y)`. -/
noncomputable def section3DongBallVecOf (B : 𝔼 (d + 1) → 𝔼 (d + 1)) : 𝔼 (d + 1) → 𝔼 (d + 1) :=
  fun y => ρ • (section3DongBallRotation P).symm
    (B (section3DongBallChart (section3DongBallRotation P) z₀ ρ y))

/-- Pulled-back scalar `y ↦ ρ² c(chart y)`. -/
noncomputable def section3DongBallScalOf (c : 𝔼 (d + 1) → ℝ) : 𝔼 (d + 1) → ℝ :=
  fun y => ρ ^ 2 * c (section3DongBallChart (section3DongBallRotation P) z₀ ρ y)

variable {ρ}

theorem section3DongBall_chart_mem (hρ : 0 < ρ) {y : 𝔼 (d + 1)}
    (hy : y ∈ Metric.ball (0 : 𝔼 (d + 1)) 1) :
    section3DongBallChart (section3DongBallRotation P) z₀ ρ y ∈ Metric.ball z₀ ρ := by
  have h := (section3DongBallChart_mem_ball_iff (section3DongBallRotation P) z₀ hρ 1 y).mpr hy
  rwa [mul_one] at h

theorem section3DongBall_aesm_pull (hρ : 0 < ρ) {G : Type*} [TopologicalSpace G]
    {φ : 𝔼 (d + 1) → G} (h : AEStronglyMeasurable φ (volume.restrict (Metric.ball z₀ ρ))) :
    AEStronglyMeasurable (fun y => φ (section3DongBallChart (section3DongBallRotation P) z₀ ρ y))
      (volume.restrict (Metric.ball 0 1)) :=
  section3DongBallChart_aestronglyMeasurable _ z₀ hρ 1 (by rw [mul_one]; exact h)

theorem section3DongBallMatOf_aesm (hρ : 0 < ρ) {A : 𝔼 (d + 1) → (𝔼 (d + 1) →L[ℝ] 𝔼 (d + 1))}
    (hA : AEStronglyMeasurable A (volume.restrict (Metric.ball z₀ ρ))) :
    AEStronglyMeasurable (section3DongBallMatOf P z₀ ρ A) (volume.restrict (Metric.ball 0 1)) :=
  (section3DongBallConjMatrix_continuous _).comp_aestronglyMeasurable
    (section3DongBall_aesm_pull P z₀ hρ hA)

theorem section3DongBallVecOf_aesm (hρ : 0 < ρ) {B : 𝔼 (d + 1) → 𝔼 (d + 1)}
    (hB : AEStronglyMeasurable B (volume.restrict (Metric.ball z₀ ρ))) :
    AEStronglyMeasurable (section3DongBallVecOf P z₀ ρ B) (volume.restrict (Metric.ball 0 1)) :=
  ((section3DongBallRotation P).symm.continuous.const_smul ρ).comp_aestronglyMeasurable
    (section3DongBall_aesm_pull P z₀ hρ hB)

theorem section3DongBallScalOf_aesm (hρ : 0 < ρ) {c : 𝔼 (d + 1) → ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Metric.ball z₀ ρ))) :
    AEStronglyMeasurable (section3DongBallScalOf P z₀ ρ c) (volume.restrict (Metric.ball 0 1)) :=
  (section3DongBall_aesm_pull P z₀ hρ hc).const_mul (ρ ^ 2)

theorem section3DongBallMatOf_bounds (hρ : 0 < ρ) {A : 𝔼 (d + 1) → (𝔼 (d + 1) →L[ℝ] 𝔼 (d + 1))}
    {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K)
    (hA : ∀ x ∈ Metric.ball z₀ ρ, ‖A x‖ ≤ K ∧ ∀ v, ν * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) :
    ∀ y ∈ Metric.ball (0 : 𝔼 (d + 1)) 1,
      (∀ α j : Fin (d + 1), |section3DongBallMatOf P z₀ ρ A y (α, j)| ≤ (min ν K⁻¹)⁻¹ ∧
        |section3DongBallMatOf P z₀ ρ A y (α, j)| ≤ K) ∧
      ∀ ξ : 𝔼 (d + 1), min ν K⁻¹ * ‖ξ‖ ^ 2 ≤ ∑ α : Fin (d + 1), ∑ j : Fin (d + 1),
        section3DongBallMatOf P z₀ ρ A y (α, j) * ξ α * ξ j := fun _ hy =>
  section3DongBallConjMatrix_dong_bounds _ _ hν hK (hA _ (section3DongBall_chart_mem P z₀ hρ hy)).1
    (hA _ (section3DongBall_chart_mem P z₀ hρ hy)).2

theorem section3DongBallVecOf_abs_le (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {B : 𝔼 (d + 1) → 𝔼 (d + 1)}
    {K : ℝ} (hB : ∀ x ∈ Metric.ball z₀ ρ, ‖B x‖ ≤ K) :
    ∀ y ∈ Metric.ball (0 : 𝔼 (d + 1)) 1, ∀ α, |section3DongBallVecOf P z₀ ρ B y α| ≤ K :=
  fun _ hy α => section3DongBall_abs_smul_symm_apply_le _ hρ hρ1 _
    (hB _ (section3DongBall_chart_mem P z₀ hρ hy)) α

theorem section3DongBallScalOf_abs_le (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {c : 𝔼 (d + 1) → ℝ}
    {K : ℝ} (hc : ∀ x ∈ Metric.ball z₀ ρ, |c x| ≤ K) :
    ∀ y ∈ Metric.ball (0 : 𝔼 (d + 1)) 1, |section3DongBallScalOf P z₀ ρ c y| ≤ K := by
  intro y hy
  simp only [section3DongBallScalOf]
  rw [abs_mul, abs_of_nonneg (sq_nonneg ρ)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hρ.le hρ1)).trans
    (hc _ (section3DongBall_chart_mem P z₀ hρ hy))

theorem section3DongBallVecOf_sup (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {B : 𝔼 (d + 1) → 𝔼 (d + 1)}
    {M : ℝ} (hB : ∀ x ∈ Metric.ball z₀ ρ, ‖B x‖ ≤ M) :
    (⨆ y : (Metric.ball (0 : 𝔼 (d + 1)) 1), ENNReal.ofReal ‖section3DongBallVecOf P z₀ ρ B y‖) ≤
      ENNReal.ofReal M := by
  refine section3_dong_ball_pointSup_le fun y hy => ?_
  simp only [section3DongBallVecOf]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, LinearIsometryEquiv.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) hρ1).trans
    (hB _ (section3DongBall_chart_mem P z₀ hρ hy))

theorem section3DongBallScalOf_sup (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {c : 𝔼 (d + 1) → ℝ}
    {M : ℝ} (hc : ∀ x ∈ Metric.ball z₀ ρ, |c x| ≤ M) :
    (⨆ y : (Metric.ball (0 : 𝔼 (d + 1)) 1), ENNReal.ofReal ‖section3DongBallScalOf P z₀ ρ c y‖) ≤
      ENNReal.ofReal M :=
  section3_dong_ball_pointSup_le fun y hy => by
    rw [Real.norm_eq_abs]; exact section3DongBallScalOf_abs_le P z₀ hρ hρ1 hc y hy

theorem section3DongBall_holder_pull (β : NNReal) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {G H : Type*}
    [NormedAddCommGroup G] [NormedAddCommGroup H] {Φ : 𝔼 (d + 1) → G} {Φt : 𝔼 (d + 1) → H}
    {M₀ M L : ℝ} (hL : 0 ≤ L)
    (hΦt : ∀ x y, ‖Φt x - Φt y‖ ≤ L * ‖Φ (section3DongBallChart (section3DongBallRotation P) z₀ ρ x) -
      Φ (section3DongBallChart (section3DongBallRotation P) z₀ ρ y)‖) (hLM : L * M₀ ≤ M)
    (hΦ : ∀ x ∈ Metric.ball z₀ ρ, ∀ y ∈ Metric.ball z₀ ρ, (P x).snd = (P y).snd →
      ‖Φ x - Φ y‖ ≤ M₀ * dist x y ^ (β : ℝ)) :
    (⨆ x : (Metric.ball (0 : 𝔼 (d + 1)) 1), ⨆ y : (Metric.ball (0 : 𝔼 (d + 1)) 1), ⨆ (_ : x ≠ y),
      ⨆ (_ : (x : 𝔼 (d + 1)) (Fin.last d) = (y : 𝔼 (d + 1)) (Fin.last d)),
        ENNReal.ofReal (‖Φt x - Φt y‖ / dist (x : 𝔼 (d + 1)) (y : 𝔼 (d + 1)) ^ (β : ℝ))) ≤
      ENNReal.ofReal M := by
  refine section3_dong_ball_partialHolder_le β (fun x : 𝔼 (d + 1) => x (Fin.last d))
    fun x hx y hy hxy hz => ?_
  have h := hΦ _ (section3DongBall_chart_mem P z₀ hρ hx) _ (section3DongBall_chart_mem P z₀ hρ hy)
    (section3DongBallRotation_level P z₀ ρ x y hz)
  rw [section3DongBallChart_dist _ z₀ hρ, Real.mul_rpow hρ.le dist_nonneg] at h
  have hD : 0 < dist x y ^ (β : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
  have hρβ : ρ ^ (β : ℝ) ≤ 1 := Real.rpow_le_one hρ.le hρ1 β.2
  have hpos : 0 < ρ ^ (β : ℝ) * dist x y ^ (β : ℝ) := mul_pos (Real.rpow_pos_of_pos hρ _) hD
  have hM₀ : 0 ≤ M₀ := by
    by_contra hneg
    linarith [(norm_nonneg _).trans h, mul_neg_of_neg_of_pos (not_le.mp hneg) hpos]
  calc ‖Φt x - Φt y‖ ≤ L * (M₀ * (ρ ^ (β : ℝ) * dist x y ^ (β : ℝ))) :=
        (hΦt x y).trans (mul_le_mul_of_nonneg_left h hL)
    _ ≤ L * (M₀ * (1 * dist x y ^ (β : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hρβ hD.le) hM₀) hL
    _ = (L * M₀) * dist x y ^ (β : ℝ) := by ring
    _ ≤ M * dist x y ^ (β : ℝ) := mul_le_mul_of_nonneg_right hLM hD.le

theorem section3DongBallVecOf_holder (β : NNReal) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {B : 𝔼 (d + 1) → 𝔼 (d + 1)} {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ x ∈ Metric.ball z₀ ρ, ∀ y ∈ Metric.ball z₀ ρ, (P x).snd = (P y).snd →
      ‖B x - B y‖ ≤ M * dist x y ^ (β : ℝ)) :
    (⨆ x : (Metric.ball (0 : 𝔼 (d + 1)) 1), ⨆ y : (Metric.ball (0 : 𝔼 (d + 1)) 1), ⨆ (_ : x ≠ y),
      ⨆ (_ : (x : 𝔼 (d + 1)) (Fin.last d) = (y : 𝔼 (d + 1)) (Fin.last d)),
        ENNReal.ofReal (‖section3DongBallVecOf P z₀ ρ B x - section3DongBallVecOf P z₀ ρ B y‖ /
          dist (x : 𝔼 (d + 1)) (y : 𝔼 (d + 1)) ^ (β : ℝ))) ≤ ENNReal.ofReal M :=
  section3DongBall_holder_pull P z₀ β hρ hρ1 hρ.le (fun x y => by
      simp only [section3DongBallVecOf]
      rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hρ,
        LinearIsometryEquiv.norm_map])
    (mul_le_of_le_one_left hM hρ1) hB

theorem section3DongBallMatOf_holder (β : NNReal) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {A : 𝔼 (d + 1) → (𝔼 (d + 1) →L[ℝ] 𝔼 (d + 1))} {K : ℝ}
    (hA : ∀ x ∈ Metric.ball z₀ ρ, ∀ y ∈ Metric.ball z₀ ρ, (P x).snd = (P y).snd →
      ‖A x - A y‖ ≤ K * dist x y ^ (β : ℝ)) :
    (⨆ x : (Metric.ball (0 : 𝔼 (d + 1)) 1), ⨆ y : (Metric.ball (0 : 𝔼 (d + 1)) 1), ⨆ (_ : x ≠ y),
      ⨆ (_ : (x : 𝔼 (d + 1)) (Fin.last d) = (y : 𝔼 (d + 1)) (Fin.last d)),
        ENNReal.ofReal (‖section3DongBallMatOf P z₀ ρ A x - section3DongBallMatOf P z₀ ρ A y‖ /
          dist (x : 𝔼 (d + 1)) (y : 𝔼 (d + 1)) ^ (β : ℝ))) ≤
      ENNReal.ofReal (((d + 1 : ℕ) : ℝ) * K) :=
  section3DongBall_holder_pull P z₀ β hρ hρ1 (Nat.cast_nonneg _)
    (fun _ _ => norm_section3DongBallConjMatrix_sub_le _ _ _) le_rfl hA

theorem section3DongBall_flux (A : 𝔼 (d + 1) → (𝔼 (d + 1) →L[ℝ] 𝔼 (d + 1)))
    (B F Dw : 𝔼 (d + 1) → 𝔼 (d + 1)) (w : 𝔼 (d + 1) → ℝ) (y : 𝔼 (d + 1)) :
    (WithLp.toLp 2 (fun α : Fin (d + 1) => ∑ j : Fin (d + 1),
        section3DongBallMatOf P z₀ ρ A y (α, j) * (ρ • (section3DongBallRotation P).symm
          (Dw (section3DongBallChart (section3DongBallRotation P) z₀ ρ y))) j) : 𝔼 (d + 1)) +
      w (section3DongBallChart (section3DongBallRotation P) z₀ ρ y) •
        section3DongBallVecOf P z₀ ρ B y - section3DongBallVecOf P z₀ ρ F y =
    ρ • (section3DongBallRotation P).symm
      ((fun x => A x (Dw x) + w x • B x - F x)
        (section3DongBallChart (section3DongBallRotation P) z₀ ρ y)) := by
  simp only [section3DongBallMatOf, section3DongBallVecOf]
  rw [section3DongBallConjMatrix_mulVec, LinearIsometryEquiv.map_smul,
    LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.map_smul,
    LinearIsometryEquiv.map_smul, map_sub, map_add, map_smul, smul_sub, smul_add, smul_comm ρ]

theorem section3DongBall_rhs (b Dw : 𝔼 (d + 1) → 𝔼 (d + 1)) (c f w : 𝔼 (d + 1) → ℝ)
    (y : 𝔼 (d + 1)) :
    (∑ α : Fin (d + 1), section3DongBallVecOf P z₀ ρ b y α * (ρ • (section3DongBallRotation P).symm
        (Dw (section3DongBallChart (section3DongBallRotation P) z₀ ρ y))) α) +
      section3DongBallScalOf P z₀ ρ c y * w (section3DongBallChart (section3DongBallRotation P) z₀ ρ y) -
      section3DongBallScalOf P z₀ ρ f y =
    ρ ^ 2 * (fun x => inner ℝ (b x) (Dw x) + c x * w x - f x)
      (section3DongBallChart (section3DongBallRotation P) z₀ ρ y) := by
  rw [section3_dong_ball_sum_mul_eq_inner]
  simp only [section3DongBallVecOf, section3DongBallScalOf, real_inner_smul_left,
    real_inner_smul_right, LinearIsometryEquiv.inner_map_map]
  ring

end Data

end PaperFormalization.Internal

end
