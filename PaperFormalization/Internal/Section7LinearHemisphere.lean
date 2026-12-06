module

public import PaperFormalization.Internal.Section7LinearSphere
public import PaperFormalization.Internal.GraphAreaTransfer
public import PaperFormalization.Internal.GraphAreaPartition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Section 7, Lemma 7.3: hemispheres as graphs

In a frame `K` with `(K (y, t)) j = t`, the open hemisphere `∂B_r(c) ∩ {s (x_j - c_j) > 0}` (`s = ±1`) is the
graph of `y ↦ s √(r² - ‖y‖²)` over `B_r(0) ⊂ ℝ^{n-1}`, the graph area factor is `r / √(r² - ‖y‖²)`, and the
flux integral `∫ F (x_j - c_j)/r dH^{n-1}` over the hemisphere is `s ∫_{B_r} F(c + K(y, s √(r² - ‖y‖²))) dy`. -/

set_option autoImplicit false

public section

open MeasureTheory Set Metric

namespace PaperFormalization.Internal

/-- Derivative of the hemisphere height. -/
theorem section7_linear_hemi_hasFDerivAt {d : ℕ} {r : ℝ} {t : EuclideanSpace ℝ (Fin d)}
    (ht : ‖t‖ < r) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => Real.sqrt (r ^ 2 - ‖y‖ ^ 2))
      ((1 / (2 * Real.sqrt (r ^ 2 - ‖t‖ ^ 2))) •
        ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) - 2 • innerSL ℝ t)) t := by
  have hne : r ^ 2 - ‖t‖ ^ 2 ≠ 0 := by
    have h0 := norm_nonneg t
    nlinarith
  exact ((hasFDerivAt_const (r ^ 2) t).sub (hasStrictFDerivAt_norm_sq t).hasFDerivAt).sqrt hne

/-- The graph area factor of the hemisphere height (either sign). -/
theorem section7_linear_hemi_jacobian {d : ℕ} {r s : ℝ} (hr : 0 < r) (hs : s = 1 ∨ s = -1)
    {t : EuclideanSpace ℝ (Fin d)} (ht : ‖t‖ < r) :
    graphAreaJacobian (fun y : EuclideanSpace ℝ (Fin d) => s * Real.sqrt (r ^ 2 - ‖y‖ ^ 2)) t =
      r / Real.sqrt (r ^ 2 - ‖t‖ ^ 2) := by
  have h0 := norm_nonneg t
  have hpos : 0 < r ^ 2 - ‖t‖ ^ 2 := by nlinarith
  have hg : 0 < Real.sqrt (r ^ 2 - ‖t‖ ^ 2) := Real.sqrt_pos.mpr hpos
  have hgsq : Real.sqrt (r ^ 2 - ‖t‖ ^ 2) ^ 2 = r ^ 2 - ‖t‖ ^ 2 := Real.sq_sqrt hpos.le
  have hd := ((section7_linear_hemi_hasFDerivAt (d := d) ht).const_mul s).fderiv
  have hnorm : ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => s * Real.sqrt (r ^ 2 - ‖y‖ ^ 2)) t‖ =
      ‖t‖ / Real.sqrt (r ^ 2 - ‖t‖ ^ 2) := by
    rw [hd, norm_smul, norm_smul, zero_sub, norm_neg, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
      innerSL_apply_norm]
    have hs1 : ‖s‖ = 1 := by rcases hs with h | h <;> simp [h]
    rw [hs1, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt (r ^ 2 - ‖t‖ ^ 2))),
      Nat.cast_ofNat, abs_two]
    field_simp
  unfold graphAreaJacobian
  rw [hnorm]
  have hval : 1 + (‖t‖ / Real.sqrt (r ^ 2 - ‖t‖ ^ 2)) ^ 2 = (r / Real.sqrt (r ^ 2 - ‖t‖ ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, hgsq]
    field_simp
    ring
  rw [hval, Real.sqrt_sq (div_pos hr hg).le]

/-- The hemisphere height is `C¹` on the open ball. -/
theorem section7_linear_hemi_contDiffOn {d : ℕ} (r s : ℝ) :
    ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) => s * Real.sqrt (r ^ 2 - ‖y‖ ^ 2))
      (ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
  refine contDiffOn_const.mul (ContDiffOn.sqrt (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn ?_)
  intro y hy
  have h1 : ‖y‖ < r := by simpa using hy
  have h0 := norm_nonneg y
  nlinarith

/-- The open hemisphere is the graph of the signed height. -/
theorem section7_linear_hemi_image {n : ℕ} {j : Fin n}
    {K : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hK : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t)
    (c : EuclideanSpace ℝ (Fin n)) {r s : ℝ} (hr : 0 < r) (hs : s = 1 ∨ s = -1) :
    graphAreaParam c K.symm 0 (fun y => s * Real.sqrt (r ^ 2 - ‖y‖ ^ 2)) ''
        ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r =
      sphere c r ∩ {x | 0 < s * (x j - c j)} := by
  have hss2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : ‖t‖ < r := by simpa using ht
    have h0 := norm_nonneg t
    have hpos : 0 < r ^ 2 - ‖t‖ ^ 2 := by nlinarith
    have hgsq := Real.sq_sqrt hpos.le
    have hg := Real.sqrt_pos.mpr hpos
    simp only [graphAreaParam, LinearIsometryEquiv.symm_symm, zero_add]
    refine ⟨?_, ?_⟩
    · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, LinearIsometryEquiv.norm_map]
      have hn := WithLp.prod_norm_sq_eq_of_L2
        (WithLp.toLp 2 (t, s * Real.sqrt (r ^ 2 - ‖t‖ ^ 2)) :
          WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      have hsq : ‖WithLp.toLp 2 (t, s * Real.sqrt (r ^ 2 - ‖t‖ ^ 2))‖ ^ 2 = r ^ 2 := by
        rw [hn]
        change ‖t‖ ^ 2 + ‖s * Real.sqrt (r ^ 2 - ‖t‖ ^ 2)‖ ^ 2 = r ^ 2
        rw [Real.norm_eq_abs, sq_abs, mul_pow, hgsq, hss2]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq
    · show 0 < s * ((c + K (WithLp.toLp 2 (t, s * Real.sqrt (r ^ 2 - ‖t‖ ^ 2)))) j - c j)
      rw [PiLp.add_apply, add_sub_cancel_left, hK, ← mul_assoc, ← sq, hss2, one_mul]
      exact hg
  · rintro ⟨hx1, hx2⟩
    set p := K.symm (x - c) with hp
    have hsnd : p.snd = x j - c j := by
      rw [hp, section7_linear_frame_snd hK (x - c), PiLp.sub_apply]
    have hnorm : ‖p‖ = r := by
      rw [hp, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
      exact mem_sphere.mp hx1
    have hsq := WithLp.prod_norm_sq_eq_of_L2 p
    rw [hnorm, Real.norm_eq_abs, sq_abs] at hsq
    have hx2' : 0 < s * p.snd := by rw [hsnd]; exact hx2
    have hp2ne : p.snd ≠ 0 := by
      intro h
      rw [h, mul_zero] at hx2'
      exact lt_irrefl 0 hx2'
    have hp2sq : 0 < p.snd ^ 2 := by positivity
    have hlt : ‖p.fst‖ < r := by
      have h1 : ‖p.fst‖ ^ 2 < r ^ 2 := by linarith
      exact (sq_lt_sq₀ (norm_nonneg _) hr.le).mp h1
    have hheight : s * Real.sqrt (r ^ 2 - ‖p.fst‖ ^ 2) = p.snd := by
      have e1 : r ^ 2 - ‖p.fst‖ ^ 2 = (s * p.snd) ^ 2 := by
        rw [mul_pow, hss2, one_mul]
        linarith
      rw [e1, Real.sqrt_sq hx2'.le, ← mul_assoc, ← sq, hss2, one_mul]
    refine ⟨p.fst, by simpa using hlt, ?_⟩
    simp only [graphAreaParam, LinearIsometryEquiv.symm_symm, zero_add]
    rw [hheight]
    have e2 : WithLp.toLp 2 (p.fst, p.snd) = p := rfl
    rw [e2, hp, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]

/-- Flux integral over an open hemisphere. -/
theorem section7_linear_hemi_integral {n : ℕ} {j : Fin n}
    {K : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hK : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t)
    (c : EuclideanSpace ℝ (Fin n)) {r s : ℝ} (hr : 0 < r) (hs : s = 1 ∨ s = -1)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x in sphere c r ∩ {x | 0 < s * (x j - c j)}, F x * ((x j - c j) / r)
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))) =
      s * ∫ t in ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r,
        F (c + K (WithLp.toLp 2 (t, s * Real.sqrt (r ^ 2 - ‖t‖ ^ 2)))) := by
  have hss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  rw [← section7_linear_hemi_image hK c hr hs,
    integral_graphAreaParam_image c K.symm 0 isOpen_ball (section7_linear_hemi_contDiffOn r s) _,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun t ht => ?_
  have ht' : ‖t‖ < r := by simpa using ht
  have h0 := norm_nonneg t
  have hpos : 0 < r ^ 2 - ‖t‖ ^ 2 := by nlinarith
  have hg := Real.sqrt_pos.mpr hpos
  rw [section7_linear_hemi_jacobian hr hs ht']
  simp only [graphAreaParam, LinearIsometryEquiv.symm_symm, zero_add, PiLp.add_apply,
    add_sub_cancel_left, hK]
  field_simp

end PaperFormalization.Internal

end
