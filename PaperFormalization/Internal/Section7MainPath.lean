module

public import PaperFormalization.Internal.Section7MainStatementsGeo
public import PaperFormalization.Internal.Section7MainPathNarrow

/-! # Theorem 1.2 (Section 7): Section7MainPath

The two-leg path estimate (`t7_path_statement`): the path inside `Ω_{5√ε}`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology

namespace PaperFormalization.Internal

theorem section7_t7_path : t7_path_statement := by
  intro n hn ε hε hε1 v hv hv0 t z ht hz
  set a := Real.sqrt ε with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 hε
  have ha2 : a ^ 2 = ε := Real.sq_sqrt hε.le
  have ha8 : a < 1 / 8 := by nlinarith
  have hε1' : ε < 1 := by linarith
  have hUo : IsOpen (t7U n hn ε) := (t7Ω n).isOpen.sdiff isClosed_closure
  set N := t7narrow n hn ε (5 * a) with hNdef
  have hNU : N ⊆ t7U n hn ε := fun x hx => hx.1
  by_cases hS : Section3.section3SupNorm N (fderiv ℝ v) = ⊤
  · rw [hS]; exact le_top
  set L := (Section3.section3SupNorm N (fderiv ℝ v)).toReal with hLdef
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hL : ∀ x ∈ N, ‖fderiv ℝ v x‖ ≤ L := by
    intro x hx
    have : ENNReal.ofReal ‖fderiv ℝ v x‖ ≤ Section3.section3SupNorm N (fderiv ℝ v) :=
      le_iSup (fun y : N => ENNReal.ofReal ‖fderiv ℝ v y‖) ⟨x, hx⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hS).1 this
  apply ENNReal.ofReal_le_of_le_toReal
  rw [div_le_iff₀ (by positivity)]
  have ht0 := norm_nonneg t
  have ht1 : ‖t‖ < 1 := by linarith
  have hhg : t7hgr ‖t‖ ≤ ‖t‖ ^ 2 := section7_hgr_le_sq (by nlinarith)
  have hhg0 := section7_hgr_nonneg ‖t‖
  have hz' : |z| < ε / 2 + t7hgr ‖t‖ := hz
  set j := t7j1 n hn with hj
  set w : EuclideanSpace ℝ (Fin (n - 1)) := (-(t j)) • EuclideanSpace.single j (1 : ℝ) with hw
  have hw_norm : ‖w‖ ≤ ‖t‖ := by
    rw [hw, norm_smul]
    simp only [PiLp.norm_single, norm_one, mul_one, norm_neg, Real.norm_eq_abs]
    simpa using PiLp.norm_apply_le t j
  have hseg1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, t7Lift n t z + τ • t7Lift n 0 (-z) ∈ N := by
    intro τ hτ
    rw [section7_lift_affine, smul_zero, add_zero]
    have e : z + τ * -z = (1 - τ) * z := by ring
    rw [e]
    refine section7_lift_mem_narrow hn hε hε1' t _ ht1 (by linarith) ?_
    rw [abs_mul, abs_of_nonneg (by linarith [hτ.2] : (0 : ℝ) ≤ 1 - τ)]
    nlinarith [abs_nonneg z, hτ.1]
  have hseg2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, t7Lift n (t + τ • w) 0 ∈ N := by
    intro τ hτ
    have hn2 := section7_shift_norm_le t j hτ.1 hτ.2
    have hn1 := norm_nonneg (t + τ • w)
    refine section7_lift_mem_narrow hn hε hε1' _ _ (by linarith) (by linarith) ?_
    rw [abs_zero]
    have := section7_hgr_nonneg ‖t + τ • w‖
    linarith
  have leg1 := section7_path_leg hv hUo hNU hL0 hL _ _ hseg1
  have leg2 := section7_path_leg hv hUo hNU hL0 hL (t7Lift n t 0) (t7Lift n w 0) (by
    intro τ hτ
    rw [section7_lift_affine, show (0 : ℝ) + τ * 0 = 0 by ring]
    exact hseg2 τ hτ)
  have e1 : t7Lift n t z + t7Lift n 0 (-z) = t7Lift n t 0 := by
    rw [section7_lift_add]; simp
  have e2 : t7Lift n t 0 + t7Lift n w 0 = t7Lift n (t + w) 0 := by
    rw [section7_lift_add]; simp
  rw [e1] at leg1
  rw [e2] at leg2
  have hr : v (t7Lift n (t + w) 0) = 0 := by
    have hmem : t7Lift n (t + w) 0 ∈ N := by simpa using hseg2 1 ⟨zero_le_one, le_rfl⟩
    refine hv0 _ (hNU hmem) ?_
    rw [section7_lift_apply_i1 hn]
    simp [hw, hj]
  rw [section7_lift_norm0 hn, abs_neg] at leg1
  rw [section7_lift_norm hn] at leg2
  rw [hr] at leg2
  have hp : |v (t7Lift n t z)| ≤ L * |z| + L * ‖w‖ := by
    have h := abs_add_le (v (t7Lift n t z) - v (t7Lift n t 0)) (v (t7Lift n t 0))
    rw [sub_add_cancel, abs_sub_comm] at h
    rw [zero_sub, abs_neg] at leg2
    linarith
  have hsum : |z| + ‖w‖ ≤ 10 * a := by
    have h16 : ‖t‖ ^ 2 ≤ 16 * a ^ 2 := by nlinarith
    nlinarith
  have := mul_le_mul_of_nonneg_left hsum hL0
  nlinarith

end PaperFormalization.Internal

end
