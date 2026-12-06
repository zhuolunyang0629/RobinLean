module

public import PaperFormalization.Internal.Section7MainStatementsHelpers
public import PaperFormalization.Internal.Section3DongBallMatrix
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Geometry of the unit configuration: the coordinate frame and the reference balls

The frame `Q x = (x′, xₙ)` (from `section3DongBallSplit`), frame coordinates of `a • eₙ`, and the elementary facts on
the balls `B(±eₙ, 1)` (contact `{0}`) and `Dᵢ = B(±(1+ε/2)eₙ, 1)` (inside `B₅`, clearance `2`). -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

section

theorem section7_geoC_fin_one_ne_zero : ¬ ((1 : Fin 2) = 0) := by decide


/-- The coordinate frame `Q x = (x′, xₙ)` exists. -/
theorem section7_geoC_frame_exists (n : ℕ) (hn : 2 ≤ n) :
    ∃ Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      t7_frame n hn Q := by
  have h : n = n - 1 + 1 := by omega
  refine ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)).trans
    (section3DongBallSplit (n - 1)), fun x => ⟨?_, fun j => ?_⟩⟩
  · simp only [LinearIsometryEquiv.trans_apply, section3DongBallSplit_snd]
    rw [LinearIsometryEquiv.piLpCongrLeft_apply]
    simp [Equiv.piCongrLeft'_apply]
    rfl
  · simp only [LinearIsometryEquiv.trans_apply, section3DongBallSplit_fst]
    rw [LinearIsometryEquiv.piLpCongrLeft_apply]
    simp [Equiv.piCongrLeft'_apply]
    rfl

variable {n : ℕ} {hn : 2 ≤ n}
  {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}

/-- The frame sends `t7Lift t z` to `(t, z)`. -/
theorem section7_geoC_frame_lift (hQ : t7_frame n hn Q) (t : EuclideanSpace ℝ (Fin (n - 1)))
    (z : ℝ) : Q (t7Lift n t z) = WithLp.toLp 2 (t, z) := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · ext j
    have := (hQ (t7Lift n t z)).2 j
    refine this.trans ?_
    simp [j.isLt]
  · have := (hQ (t7Lift n t z)).1
    refine this.trans ?_
    simp

theorem section7_geoC_frame_iff (hQ : t7_frame n hn Q) (x : EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) :
    Q x = WithLp.toLp 2 (t, z) ↔ x = t7Lift n t z := by
  rw [← section7_geoC_frame_lift hQ t z]
  exact Q.injective.eq_iff

/-- The frame sends `a • eₙ` to `(0, a)`. -/
theorem section7_geoC_frame_eN (hQ : t7_frame n hn Q) (a : ℝ) :
    Q (a • t7eN n hn) = WithLp.toLp 2 (0, a) := by
  have hl : a • t7eN n hn = t7Lift n 0 a := by
    ext j
    by_cases hj : (j : ℕ) < n - 1
    · have hne : j ≠ t7iN n hn := fun h => by
        rw [h] at hj
        exact lt_irrefl _ hj
      simp [t7eN, t7Lift, PiLp.single_apply, hj, hne]
    · have heq : j = t7iN n hn := Fin.ext (by simp; omega)
      subst heq
      simp [t7Lift]
  rw [hl, section7_geoC_frame_lift hQ]

theorem section7_geoC_frame_symm_eN (hQ : t7_frame n hn Q) :
    Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) = t7eN n hn := by
  rw [← section7_geoC_frame_eN hQ 1, one_smul, LinearIsometryEquiv.symm_apply_apply]

/-- Squared distance to `a • eₙ` in frame coordinates. -/
theorem section7_geoC_frame_norm_sq (hQ : t7_frame n hn Q) (x : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    ‖x - a • t7eN n hn‖ ^ 2 = ‖(Q x).fst‖ ^ 2 + ((Q x).snd - a) ^ 2 := by
  rw [← Q.norm_map, map_sub, section7_geoC_frame_eN hQ, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

end

section

theorem section7_geoC_norm_eN (n : ℕ) (hn : 2 ≤ n) : ‖t7eN n hn‖ = 1 := by
  simp [t7eN]

theorem section7_geoC_norm_smul_eN (n : ℕ) (hn : 2 ≤ n) (a : ℝ) : ‖a • t7eN n hn‖ = |a| := by
  rw [norm_smul, section7_geoC_norm_eN, mul_one, Real.norm_eq_abs]

/-- The reference shapes touch only at the origin. -/
theorem section7_geoC_contact (n : ℕ) (hn : 2 ≤ n) :
    closure (t7B n hn 0 : Set (EuclideanSpace ℝ (Fin n))) ∩
      closure (t7B n hn 1 : Set (EuclideanSpace ℝ (Fin n))) = {0} := by
  show closure (Metric.ball ((if (0 : Fin 2) = 0 then (1 : ℝ) else -1) • t7eN n hn) 1) ∩
      closure (Metric.ball ((if (1 : Fin 2) = 0 then (1 : ℝ) else -1) • t7eN n hn) 1) = {0}
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  simp only [h10, ↓reduceIte, one_smul, neg_smul]
  rw [closure_ball _ one_ne_zero, closure_ball _ one_ne_zero]
  ext x
  simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, Set.mem_singleton_iff,
    sub_neg_eq_add]
  have he := section7_geoC_norm_eN n hn
  constructor
  · rintro ⟨h0, h1⟩
    have hp := parallelogram_law_with_norm ℝ x (t7eN n hn)
    have hx := norm_nonneg x
    have ha := norm_nonneg (x + t7eN n hn)
    have hs := norm_nonneg (x - t7eN n hn)
    have : ‖x‖ = 0 := by nlinarith
    exact norm_eq_zero.1 this
  · rintro rfl
    simp [he]

variable {n : ℕ} {hn : 2 ≤ n}

theorem section7_geoC_norm_center {ε : ℝ} (hε : 0 < ε) (i : Fin 2) :
    ‖(if i = 0 then 1 + ε / 2 else -(1 + ε / 2)) • t7eN n hn‖ = 1 + ε / 2 := by
  rw [section7_geoC_norm_smul_eN]
  split_ifs
  · exact abs_of_pos (by linarith)
  · rw [abs_neg]
    exact abs_of_pos (by linarith)

theorem section7_geoC_D_inside {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) (i : Fin 2) :
    (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) ⊆ (t7Ω n : Set (EuclideanSpace ℝ (Fin n))) := by
  show Metric.ball _ 1 ⊆ Metric.ball 0 5
  apply Metric.ball_subset_ball'
  rw [dist_zero_right, section7_geoC_norm_center hε]
  linarith

theorem section7_geoC_D_norm_lt {ε : ℝ} (hε : 0 < ε) {i : Fin 2} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n)))) : ‖x‖ < 2 + ε / 2 := by
  have hx' : dist x ((if i = 0 then 1 + ε / 2 else -(1 + ε / 2)) • t7eN n hn) < 1 := hx
  rw [dist_eq_norm] at hx'
  have := norm_le_norm_add_norm_sub' x ((if i = 0 then 1 + ε / 2 else -(1 + ε / 2)) • t7eN n hn)
  rw [section7_geoC_norm_center hε] at this
  linarith

theorem section7_geoC_clearance {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ x ∈ (t7D n hn ε 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ t7D n hn ε 1,
      ∀ y ∈ frontier (t7Ω n : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y := by
  refine ⟨2, one_lt_two, fun x hx y hy => ?_⟩
  have hy' : y ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 5) := hy
  rw [frontier_ball _ (by norm_num), mem_sphere_zero_iff_norm] at hy'
  have hxn : ‖x‖ < 2 + ε / 2 := by
    rcases hx with hx | hx
    · exact section7_geoC_D_norm_lt hε hx
    · exact section7_geoC_D_norm_lt hε hx
  rw [dist_eq_norm]
  have := norm_sub_norm_le y x
  rw [norm_sub_rev] at this
  linarith

end

end PaperFormalization.Internal

end
