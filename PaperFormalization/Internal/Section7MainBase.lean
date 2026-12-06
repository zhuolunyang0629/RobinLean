module

public import PaperFormalization.Internal.Section7MainStatementsGeo
public import PaperFormalization.Internal.Section7MainPathNarrow
public import PaperFormalization.Internal.Section7MainSign

/-! # Theorem 1.2 (Section 7): Section7MainBase

The baseline bound (`t7_baseline_of_sign_statement`): `sup ≥ 1` by the mean value theorem from the pointwise sign bound. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology

namespace PaperFormalization.Internal

theorem section7_t7_baseline_of_sign : t7_baseline_of_sign_statement := by
  intro hSign hL7 n hn γ hγ k ε u hε hε4 hsol v hv hae r hr
  obtain ⟨hsU, -⟩ := hSign hL7 n hn γ hγ k ε u hε4 hsol
  have hsg := hsU v hv.continuousOn hae
  have hUo : IsOpen (t7U n hn ε) := (t7Ω n).isOpen.sdiff isClosed_closure
  set N := t7narrow n hn ε r with hNdef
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
  set s : ℝ := min r 1 / 2 with hsdef
  have hs0 : 0 < s := by have := lt_min hr one_pos; linarith
  have hsr : s < r := by have := min_le_left r 1; linarith
  have hs1 : s < 1 := by have := min_le_right r 1; linarith
  have hε1 : ε < 1 := by linarith
  set j := t7j1 n hn with hj
  set e : EuclideanSpace ℝ (Fin (n - 1)) := EuclideanSpace.single j s with he
  have hen : ‖e‖ = s := by
    rw [he, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hs0]
  have hdN : ∀ τ ∈ Set.Icc (0 : ℝ) 1, t7Lift n 0 0 + τ • t7Lift n e 0 ∈ N := by
    intro τ hτ
    rw [section7_lift_affine, show (0 : ℝ) + τ * 0 = 0 by ring]
    have hn' : ‖(0 : EuclideanSpace ℝ (Fin (n - 1))) + τ • e‖ ≤ s := by
      rw [zero_add, norm_smul, hen, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      nlinarith [hτ.2]
    refine section7_lift_mem_narrow hn hε hε1 _ _ (by linarith) (by linarith) ?_
    rw [abs_zero]
    have := section7_hgr_nonneg ‖(0 : EuclideanSpace ℝ (Fin (n - 1))) + τ • e‖
    linarith
  have h0N : t7Lift n 0 0 ∈ N := by simpa using hdN 0 ⟨le_rfl, zero_le_one⟩
  have h1N : t7Lift n e 0 ∈ N := by
    have := hdN 1 ⟨zero_le_one, le_rfl⟩
    simpa [section7_lift_zero] using this
  rw [section7_lift_zero] at h0N hdN
  have leg := section7_path_leg hv hUo hNU hL0 hL 0 (t7Lift n e 0) (by simpa using hdN)
  rw [zero_add, section7_lift_norm hn, hen] at leg
  have hv0 : v 0 = 0 := by
    have h := hsg 0 (hNU h0N)
    have a1 := (h.1 (by simp)); have a2 := h.2 (by simp)
    simp at a1 a2
    linarith
  have hd : s ≤ v (t7Lift n e 0) := by
    have h := (hsg _ (hNU h1N)).1 (by rw [section7_lift_apply_i1 hn]; simp [he, hj, hs0.le])
    rw [section7_lift_apply_i1 hn] at h
    simpa [he, hj] using h
  rw [hv0, sub_zero] at leg
  have := le_abs_self (v (t7Lift n e 0))
  nlinarith

end PaperFormalization.Internal

end
