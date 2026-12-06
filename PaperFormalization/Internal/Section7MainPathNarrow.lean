module

public import PaperFormalization.Internal.Section7MainStatementsGeo
public import PaperFormalization.Internal.Section7MainPathLift
public import PaperFormalization.Internal.Section5UHGapPathArith

/-! # Theorem 1.2 (Section 7): Section7MainPathNarrow

Membership of lifted points in the narrow region, the vertical/shift norm lemmas and the mean-value leg estimate. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology

namespace PaperFormalization.Internal

theorem section7_hgr_nonneg (s : ℝ) : 0 ≤ t7hgr s := by
  have : Real.sqrt (1 - s ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg s])
  simp only [t7hgr]; linarith

theorem section7_hgr_le_one (s : ℝ) : t7hgr s ≤ 1 := by
  have := Real.sqrt_nonneg (1 - s ^ 2)
  simp only [t7hgr]; linarith

theorem section7_lift_mem_narrow {n : ℕ} (hn : 2 ≤ n) {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (s : EuclideanSpace ℝ (Fin (n - 1))) (w : ℝ) (hs : ‖s‖ < 1) (hsr : ‖s‖ < r)
    (hw : |w| < ε / 2 + t7hgr ‖s‖) : t7Lift n s w ∈ t7narrow n hn ε r := by
  have hh0 := section7_hgr_nonneg ‖s‖
  have hh1 := section7_hgr_le_one ‖s‖
  have hw' := abs_lt.1 hw
  have hq : Real.sqrt (1 - ‖s‖ ^ 2) ^ 2 = 1 - ‖s‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith [norm_nonneg s])
  have hq0 := Real.sqrt_nonneg (1 - ‖s‖ ^ 2)
  have hhdef : t7hgr ‖s‖ = 1 - Real.sqrt (1 - ‖s‖ ^ 2) := rfl
  have hN := section7_lift_apply_iN hn s w
  have hxp := section7_xp_lift hn s w
  refine ⟨⟨?_, ?_⟩, by rw [hxp]; exact hs, ?_, ?_, by rw [hxp]; exact hsr⟩
  · show t7Lift n s w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 5
    rw [mem_ball_zero_iff]
    have := section7_lift_norm_sq hn s w
    by_contra hcon
    nlinarith [norm_nonneg (t7Lift n s w), norm_nonneg s]
  · intro hcl
    rw [closure_union] at hcl
    have key : ∀ a : ℝ, t7Lift n s w ∈ closure (Metric.ball (a • t7eN n hn) 1) →
        (a = 1 + ε / 2 ∨ a = -(1 + ε / 2)) → False := by
      intro a ha hia
      have h1 := Metric.closure_ball_subset_closedBall ha
      rw [mem_closedBall_iff_norm] at h1
      have h2 := section7_lift_sub_norm_sq hn s w a
      have h3 : ‖t7Lift n s w - a • t7eN n hn‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (t7Lift n s w - a • t7eN n hn)]
      rcases hia with rfl | rfl <;> nlinarith
    rcases hcl with h | h
    · exact key (1 + ε / 2) (by simpa using h) (Or.inl rfl)
    · exact key (-(1 + ε / 2)) (by simpa using h) (Or.inr rfl)
  · show -ε / 2 - t7hgr (t7xp n hn (t7Lift n s w)) < (t7Lift n s w) (t7iN n hn)
    rw [hxp, hN]; linarith
  · show (t7Lift n s w) (t7iN n hn) < ε / 2 + t7hgr (t7xp n hn (t7Lift n s w))
    rw [hxp, hN]; linarith

theorem section7_hgr_le_sq {s : ℝ} (hs : s ^ 2 ≤ 1) : t7hgr s ≤ s ^ 2 := by
  have h0 : 0 ≤ 1 - s ^ 2 := by linarith
  have : 1 - s ^ 2 ≤ Real.sqrt (1 - s ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  simp only [t7hgr]; linarith

theorem section7_path_leg {n : ℕ} {U N : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiffOn ℝ 1 v U) (hU : IsOpen U) (hN : N ⊆ U) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ N, ‖fderiv ℝ v x‖ ≤ L) (a d : EuclideanSpace ℝ (Fin n))
    (hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, a + τ • d ∈ N) : |v (a + d) - v a| ≤ L * ‖d‖ := by
  have h := section5_uh_abs_sub_le_of_path (v := v) (γ := fun τ : ℝ => a + τ • d)
    (γ' := fun _ => d) (L := L) (M := ‖d‖) hL0
    (fun τ _ => by simpa using ((hasDerivAt_id τ).smul_const d).const_add a)
    (fun τ hτ => ⟨(hv.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hN (hseg τ hτ))),
      hL _ (hseg τ hτ)⟩) (fun _ _ => le_rfl)
  simpa using h

theorem section7_shift_norm_le {n : ℕ} (t : EuclideanSpace ℝ (Fin (n - 1))) (j : Fin (n - 1)) {τ : ℝ}
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ‖t + τ • ((-(t j)) • EuclideanSpace.single j (1 : ℝ))‖ ≤ ‖t‖ := by
  have e : t + τ • ((-(t j)) • EuclideanSpace.single j (1 : ℝ)) =
      t - (τ * t j) • EuclideanSpace.single j (1 : ℝ) := by
    rw [smul_smul, sub_eq_add_neg, ← neg_smul]; congr 2; ring
  rw [e]
  have h := norm_sub_sq_real t ((τ * t j) • EuclideanSpace.single j (1 : ℝ))
  rw [inner_smul_right, norm_smul] at h
  simp only [EuclideanSpace.inner_single_right, PiLp.norm_single, norm_one, mul_one,
    one_mul, conj_trivial, Real.norm_eq_abs] at h
  by_contra hcon
  have hc := not_le.1 hcon
  have : ‖t‖ ^ 2 < ‖t - (τ * t j) • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 := by
    nlinarith [norm_nonneg t]
  have habs : |τ * t j| ^ 2 = (τ * t j) ^ 2 := sq_abs _
  nlinarith [sq_nonneg (t j), mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg (τ * t j),
    mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (t j))]

end PaperFormalization.Internal

end
