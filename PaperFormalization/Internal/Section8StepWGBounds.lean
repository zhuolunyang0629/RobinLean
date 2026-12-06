module

public import PaperFormalization.Internal.Section8StatementsHelpers
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # STEPW-G (Section 8): elementary bounds

Power comparisons for the `(σ' − 1, s)` weight, the Lipschitz and first-order Taylor bounds of the
inverse face-bonding coefficients `Γᵢ⁻¹` at the origin (from `s8FaceBonding`), the fibre-average
bound, and membership of the fibre points `X(t, z)` in the gap set. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Internal.A52

/-- `r^a ≤ R^(a−b) r^b` for `0 ≤ r ≤ R` and `0 < b ≤ a`. -/
theorem section8_stepwg_rpow_le_mul {r R a b : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (hb : 0 < b)
    (hba : b ≤ a) : r ^ a ≤ R ^ (a - b) * r ^ b := by
  rcases hr.eq_or_lt with h0 | hr0
  · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow hb.ne', mul_zero]
  · have h1 : r ^ a = r ^ (a - b) * r ^ b := by
      rw [← Real.rpow_add hr0]; congr 1; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr0.le hrR (by linarith))
      (Real.rpow_nonneg hr0.le _)

/-- Lower bound of the weight: `r^(1+σ'−2s) ≤ r^(σ'−1) (c + r²)^(1−s)`. -/
theorem section8_stepwg_weight_lower {r c σ' s : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hs : s ≤ 1) :
    r ^ (1 + σ' - 2 * s) ≤ r ^ (σ' - 1) * (c + r ^ 2) ^ (1 - s) := by
  have h2 : r ^ (2 - 2 * s) ≤ (c + r ^ 2) ^ (1 - s) := by
    have e : r ^ (2 - 2 * s) = (r ^ 2) ^ (1 - s) := by
      rw [← Real.rpow_natCast_mul hr.le]; congr 1; push_cast; ring
    rw [e]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have e2 : r ^ (1 + σ' - 2 * s) = r ^ (σ' - 1) * r ^ (2 - 2 * s) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hr.le _)

/-- Lipschitz bound of a face-bonding coefficient at the origin. -/
theorem section8_stepwg_face_lip {d : ℕ} {R γ₀ Λ : ℝ} {Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : s8FaceBonding R γ₀ Λ Γ) (i : Fin 2) {t : EuclideanSpace ℝ (Fin d)}
    (ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    |Γ i t - Γ i 0| ≤ Λ * ‖t‖ := by
  obtain ⟨-, hc, hd, -⟩ := hB i
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg t) (mem_ball_zero_iff.1 ht))
  have hdiff : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, DifferentiableAt ℝ (Γ i) x :=
    fun x hx => (hc.differentiableOn one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
  have hmv := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) R).norm_image_sub_le_of_norm_fderiv_le
    hdiff hd h0 ht
  rwa [sub_zero, Real.norm_eq_abs] at hmv

/-- First-order Taylor bound of a face-bonding coefficient at the origin. -/
theorem section8_stepwg_face_taylor {d : ℕ} {R γ₀ Λ : ℝ}
    {Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : s8FaceBonding R γ₀ Λ Γ) (i : Fin 2) {t : EuclideanSpace ℝ (Fin d)}
    (ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    |Γ i t - Γ i 0 - fderiv ℝ (Γ i) 0 t| ≤ Λ * ‖t‖ * ‖t‖ := by
  obtain ⟨-, hc, hd, hL⟩ := hB i
  have h0R : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg t) (mem_ball_zero_iff.1 ht))
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hd 0 h0R)
  let S := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩ Metric.closedBall 0 ‖t‖
  have hS : Convex ℝ S := (convex_ball _ _).inter (convex_closedBall _ _)
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ S := ⟨h0R, by simp⟩
  have htS : t ∈ S := ⟨ht, by simp⟩
  have hDΓ : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, DifferentiableAt ℝ (Γ i) x :=
    fun x hx => (hc.differentiableOn one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => Γ i x - fderiv ℝ (Γ i) 0 x
  have hdiff : ∀ x ∈ S, DifferentiableAt ℝ g x := fun x hx =>
    (hDΓ x hx.1).sub (fderiv ℝ (Γ i) 0).differentiableAt
  have hbound : ∀ x ∈ S, ‖fderiv ℝ g x‖ ≤ Λ * ‖t‖ := by
    intro x hx
    have hfd : fderiv ℝ g x = fderiv ℝ (Γ i) x - fderiv ℝ (Γ i) 0 :=
      ((hDΓ x hx.1).hasFDerivAt.sub (fderiv ℝ (Γ i) 0).hasFDerivAt).fderiv
    rw [hfd]
    refine (hL x hx.1 0 h0R).trans ?_
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx.2) hΛ
  have hmv := hS.norm_image_sub_le_of_norm_fderiv_le hdiff hbound h0 htS
  have e : Γ i t - Γ i 0 - fderiv ℝ (Γ i) 0 t = g t - g 0 := by
    simp only [g, map_zero, sub_zero]; ring
  rw [e, ← Real.norm_eq_abs]
  simpa using hmv

/-- `|A⁻¹ − B⁻¹| ≤ e/γ₀²` for `A, B ≥ γ₀ > 0` and `|A − B| ≤ e`. -/
theorem section8_stepwg_inv_sub_le {A B γ₀ e : ℝ} (hγ₀ : 0 < γ₀) (hA : γ₀ ≤ A) (hB : γ₀ ≤ B)
    (he : |A - B| ≤ e) : |A⁻¹ - B⁻¹| ≤ e / γ₀ ^ 2 := by
  have hA0 : 0 < A := lt_of_lt_of_le hγ₀ hA
  have hB0 : 0 < B := lt_of_lt_of_le hγ₀ hB
  rw [inv_sub_inv hA0.ne' hB0.ne', abs_div, abs_of_pos (mul_pos hA0 hB0), abs_sub_comm,
    div_le_div_iff₀ (mul_pos hA0 hB0) (by positivity)]
  have hAB : γ₀ ^ 2 ≤ A * B := by nlinarith
  have he0 : 0 ≤ e := (abs_nonneg _).trans he
  calc |A - B| * γ₀ ^ 2 ≤ e * γ₀ ^ 2 := mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ e * (A * B) := mul_le_mul_of_nonneg_left hAB he0

/-- Algebraic first-order expansion of `A⁻¹` around `B`. -/
theorem section8_stepwg_inv_taylor_alg {A B D γ₀ L₁ L₂ L₃ : ℝ} (hγ₀ : 0 < γ₀) (hA : γ₀ ≤ A)
    (hB : γ₀ ≤ B) (h1 : |A - B| ≤ L₁) (h2 : |A - B - D| ≤ L₂) (h3 : |D| ≤ L₃) :
    |A⁻¹ - B⁻¹ + B⁻¹ ^ 2 * D| ≤ L₂ / γ₀ ^ 2 + L₃ * L₁ / γ₀ ^ 3 := by
  have hA0 : 0 < A := lt_of_lt_of_le hγ₀ hA
  have hB0 : 0 < B := lt_of_lt_of_le hγ₀ hB
  have e : A⁻¹ - B⁻¹ + B⁻¹ ^ 2 * D =
      -(A - B - D) * (A⁻¹ * B⁻¹) + D * (A - B) * (A⁻¹ * B⁻¹ ^ 2) := by
    field_simp; ring
  have hAi : A⁻¹ ≤ γ₀⁻¹ := inv_anti₀ hγ₀ hA
  have hBi : B⁻¹ ≤ γ₀⁻¹ := inv_anti₀ hγ₀ hB
  have hAi0 : 0 < A⁻¹ := inv_pos.2 hA0
  have hBi0 : 0 < B⁻¹ := inv_pos.2 hB0
  have hγi : 0 ≤ γ₀⁻¹ := inv_nonneg.2 hγ₀.le
  have hp1 : A⁻¹ * B⁻¹ ≤ γ₀⁻¹ * γ₀⁻¹ := mul_le_mul hAi hBi hBi0.le hγi
  have hp2 : A⁻¹ * B⁻¹ ^ 2 ≤ γ₀⁻¹ * γ₀⁻¹ ^ 2 :=
    mul_le_mul hAi (pow_le_pow_left₀ hBi0.le hBi 2) (by positivity) hγi
  have hL₁ : 0 ≤ L₁ := (abs_nonneg _).trans h1
  have hL₂ : 0 ≤ L₂ := (abs_nonneg _).trans h2
  have hL₃ : 0 ≤ L₃ := (abs_nonneg _).trans h3
  have hq1 : L₂ / γ₀ ^ 2 = L₂ * (γ₀⁻¹ * γ₀⁻¹) := by field_simp
  have hq2 : L₃ * L₁ / γ₀ ^ 3 = L₃ * L₁ * (γ₀⁻¹ * γ₀⁻¹ ^ 2) := by field_simp
  have t1 : |-(A - B - D) * (A⁻¹ * B⁻¹)| ≤ L₂ * (γ₀⁻¹ * γ₀⁻¹) := by
    rw [abs_mul (-(A - B - D)) (A⁻¹ * B⁻¹), abs_neg, abs_of_pos (mul_pos hAi0 hBi0)]
    exact mul_le_mul h2 hp1 (by positivity) hL₂
  have t2 : |D * (A - B) * (A⁻¹ * B⁻¹ ^ 2)| ≤ L₃ * L₁ * (γ₀⁻¹ * γ₀⁻¹ ^ 2) := by
    rw [abs_mul (D * (A - B)) (A⁻¹ * B⁻¹ ^ 2), abs_mul D (A - B),
      abs_of_pos (mul_pos hAi0 (pow_pos hBi0 2))]
    exact mul_le_mul (mul_le_mul h3 h1 (abs_nonneg _) hL₃) hp2 (by positivity) (mul_nonneg hL₃ hL₁)
  rw [e, hq1, hq2]
  exact (abs_add_le _ _).trans (add_le_add t1 t2)

/-- The fibre average of a function bounded by `K` on `(-ε, ε)` is bounded by `K`. -/
theorem section8_stepwg_fibre_avg_le {ε K : ℝ} (hε : 0 < ε) (f : ℝ → ℝ)
    (hf : ∀ z ∈ Set.Ioo (-ε) ε, |f z| ≤ K) :
    |(2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, f z| ≤ K := by
  have hI := norm_setIntegral_le_of_norm_le_const_ae (μ := (volume : Measure ℝ))
    (s := Set.Ioo (-ε) ε) (f := f) (C := K) (by simp)
    (ae_restrict_of_forall_mem measurableSet_Ioo (by simpa [Real.norm_eq_abs] using hf))
  have hv : (volume : Measure ℝ).real (Set.Ioo (-ε) ε) = 2 * ε := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
  rw [hv, Real.norm_eq_abs] at hI
  rw [abs_mul, abs_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < 2 * ε)),
    inv_mul_le_iff₀ (by linarith : (0 : ℝ) < 2 * ε)]
  linarith

/-- The fibre point `X(t, z)` lies in the gap set over `ball 0 r`. -/
theorem section8_stepwg_fibre_mem {n : ℕ} {R₀ ε r : ℝ} (hε : 0 < ε)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {t : EuclideanSpace ℝ (Fin (n - 1))} (hδ : 0 ≤ h 0 t - h 1 t) (htr : ‖t‖ < r) (hrR : r ≤ R₀)
    {z : ℝ} (hz : z ∈ Set.Ioo (-ε) ε) :
    a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))) ∈
      Section3.section3GapSet Set.univ a Q ε R₀ h 0 r := by
  have hQ : Q (a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) /
      (2 * ε))) - a) = WithLp.toLp 2 (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) /
      (2 * ε)) := by
    rw [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply]
  have hl0 : 0 < (z + ε) / (2 * ε) := div_pos (by linarith [hz.1]) (by linarith)
  have hl1 : (z + ε) / (2 * ε) < 1 := (div_lt_one (by linarith)).2 (by linarith [hz.2])
  have hδ' : 0 < ε + h 0 t - h 1 t := by linarith
  have e : (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε) = (ε + h 0 t - h 1 t) * ((z + ε) / (2 * ε)) :=
    mul_div_assoc _ _ _
  have p1 : 0 < (ε + h 0 t - h 1 t) * ((z + ε) / (2 * ε)) := mul_pos hδ' hl0
  have p2 : (ε + h 0 t - h 1 t) * ((z + ε) / (2 * ε)) < ε + h 0 t - h 1 t := by
    nlinarith
  refine ⟨Set.mem_univ _, ?_, ?_, ?_, ?_⟩
  · simp only [hQ, WithLp.toLp_fst]; exact lt_of_lt_of_le htr hrR
  · simp only [hQ, WithLp.toLp_fst, WithLp.toLp_snd]; rw [e]; linarith
  · simp only [hQ, WithLp.toLp_fst, WithLp.toLp_snd]; rw [e]; linarith
  · simp only [hQ, WithLp.toLp_fst, sub_zero]; exact htr

end PaperFormalization.Internal

end
