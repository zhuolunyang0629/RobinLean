module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Theorem 1.2 (Section 7): the face estimate analysis (Section7MainFaceLimit)

Support for the face estimate: the first-order Taylor bound in a convex set on
which the derivative is `β`-Hölder, and the limit `δ → 0` of uniform Taylor bounds for approximations `G δ → g`
(pointwise), which yields the derivative bound and the Taylor bound for a function `g` differentiable at `0`. -/

set_option autoImplicit false

public section

open scoped NNReal Topology
open Filter

namespace PaperFormalization.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order Taylor bound in a convex set on which the derivative is `β`-Hölder. -/
theorem section7_face_taylor_convex {S : Set E} (hS : Convex ℝ S) {v : E → ℝ}
    (hv : ∀ x ∈ S, DifferentiableAt ℝ v x) {β L : ℝ} (hL : 0 ≤ L) (hβ : 0 ≤ β)
    (hhol : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ L * ‖x - y‖ ^ β)
    {p q : E} (hp : p ∈ S) (hq : q ∈ S) :
    |v q - v p - fderiv ℝ v p (q - p)| ≤ L * ‖q - p‖ ^ β * ‖q - p‖ := by
  set T : Set E := S ∩ Metric.closedBall p ‖q - p‖ with hTdef
  have hT : Convex ℝ T := hS.inter (convex_closedBall p _)
  have hpT : p ∈ T := ⟨hp, Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hqT : q ∈ T := ⟨hq, by rw [Metric.mem_closedBall, dist_eq_norm]⟩
  have hf : ∀ x ∈ T, HasFDerivWithinAt (fun y => v y - fderiv ℝ v p y)
      (fderiv ℝ v x - fderiv ℝ v p) T x := fun x hx =>
    ((hv x hx.1).hasFDerivAt.sub (fderiv ℝ v p).hasFDerivAt).hasFDerivWithinAt
  have hb : ∀ x ∈ T, ‖fderiv ℝ v x - fderiv ℝ v p‖ ≤ L * ‖q - p‖ ^ β := by
    intro x hx
    refine (hhol x hx.1 p hp).trans (mul_le_mul_of_nonneg_left ?_ hL)
    have hx2 : ‖x - p‖ ≤ ‖q - p‖ := by
      have := hx.2
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
    exact Real.rpow_le_rpow (norm_nonneg _) hx2 hβ
  have h := hT.norm_image_sub_le_of_norm_hasFDerivWithin_le hf hb hpT hqT
  rw [Real.norm_eq_abs] at h
  have e : v q - fderiv ℝ v p q - (v p - fderiv ℝ v p p) = v q - v p - fderiv ℝ v p (q - p) := by
    rw [map_sub]; ring
  rw [← e]
  exact h

/-- The little-o remainder of a function differentiable at `0`. -/
theorem section7_face_littleO {g : E → ℝ} (hg : DifferentiableAt ℝ g 0) {c : ℝ} (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : E, ‖x‖ < ρ → |g x - g 0 - fderiv ℝ g 0 x| ≤ c * ‖x‖ := by
  have h := hg.hasFDerivAt.isLittleO.def hc
  have h2 := Metric.eventually_nhds_iff.1 h
  refine ⟨h2.choose, h2.choose_spec.1, fun x hx => ?_⟩
  have := h2.choose_spec.2 (y := x) (by rwa [dist_zero_right])
  simpa [Real.norm_eq_abs] using this

/-- Scaling of the remainder weight: `‖τ • t‖ ^ e ≤ τ * ‖t‖ ^ e` for `τ ∈ (0, 1]`, `e ≥ 1`. -/
theorem section7_face_rpow_smul_le {t : E} {τ e : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (he : 1 ≤ e) :
    ‖τ • t‖ ^ e ≤ τ * ‖t‖ ^ e := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ, Real.mul_rpow hτ.le (norm_nonneg _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  calc τ ^ e ≤ τ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hτ hτ1 he
    _ = τ := Real.rpow_one τ

theorem section7_face_le_of_forall_pos {a b : ℝ} (h : ∀ θ : ℝ, 0 < θ → a ≤ b + θ) : a ≤ b := by
  by_contra hab
  have hab' := not_le.mp hab
  have := h ((a - b) / 2) (by linarith)
  linarith

/-- Core of the limit `δ → 0` at one point `t`. -/
theorem section7_face_limit_point {g : E → ℝ} (hg : DifferentiableAt ℝ g 0)
    {G A : ℝ → E → ℝ} {K M δ₀ e : ℝ} (hK : 0 ≤ K) (he : 1 ≤ e) (hδ₀ : 0 < δ₀)
    (hAsmul : ∀ (δ τ : ℝ) (x : E), A δ (τ • x) = τ * A δ x)
    (hAbd : ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ x : E, |A δ x| ≤ M * ‖x‖)
    (hTay : ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ x : E, ‖x‖ < 1 / 2 →
      |G δ x - G δ 0 - A δ x| ≤ K * ‖x‖ ^ e)
    (hlim : ∀ x : E, ‖x‖ < 1 / 2 → ∀ η : ℝ, 0 < η → ∃ δ₁ : ℝ, 0 < δ₁ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₁ → |G δ x - g x| ≤ η)
    {t : E} (ht : ‖t‖ < 1 / 2) {θ : ℝ} (hθ : 0 < θ) :
    |g t - g 0 - fderiv ℝ g 0 t| ≤ 2 * K * ‖t‖ ^ e + θ ∧
      |fderiv ℝ g 0 t| ≤ M * ‖t‖ + K * ‖t‖ ^ e + θ := by
  have hrem0 := section7_face_littleO hg (c := θ / 4) (by positivity)
  set ρ : ℝ := hrem0.choose with hρdef
  have hρ : 0 < ρ := hrem0.choose_spec.1
  have hrem := hrem0.choose_spec.2
  set τ : ℝ := min 1 (ρ / 2) with hτdef
  have hτ0 : 0 < τ := lt_min one_pos (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτρ : τ ≤ ρ / 2 := min_le_right _ _
  have hnt := norm_nonneg t
  have hτt : ‖τ • t‖ = τ * ‖t‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ0]
  have hτt1 : ‖τ • t‖ < 1 / 2 := by rw [hτt]; nlinarith
  have hτtρ : ‖τ • t‖ < ρ := by rw [hτt]; nlinarith
  set η : ℝ := θ * τ / 16 with hηdef
  have hη : 0 < η := by positivity
  have hη16 : η ≤ θ / 16 := by rw [hηdef]; nlinarith
  have l1 := hlim t ht η hη
  have l2 := hlim (τ • t) hτt1 η hη
  have l3 := hlim 0 (by simp) η hη
  set m : ℝ := min (min l1.choose l2.choose) (min l3.choose δ₀) with hmdef
  have hm : 0 < m := lt_min (lt_min l1.choose_spec.1 l2.choose_spec.1)
    (lt_min l3.choose_spec.1 hδ₀)
  have hm1 : m ≤ l1.choose := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ l2.choose := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ l3.choose := (min_le_right _ _).trans (min_le_left _ _)
  have hm0 : m ≤ δ₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hδ : 0 < m / 2 := by positivity
  have a1 := abs_le.mp (l1.choose_spec.2 (m / 2) hδ (by linarith))
  have a2 := abs_le.mp (l2.choose_spec.2 (m / 2) hδ (by linarith))
  have a3 := abs_le.mp (l3.choose_spec.2 (m / 2) hδ (by linarith))
  have T1 := abs_le.mp (hTay (m / 2) hδ (by linarith) t ht)
  have T2 := abs_le.mp (hTay (m / 2) hδ (by linarith) (τ • t) hτt1)
  have R := abs_le.mp (hrem (τ • t) hτtρ)
  rw [hAsmul] at T2
  rw [map_smul, smul_eq_mul] at R
  have hsc : K * ‖τ • t‖ ^ e ≤ τ * (K * ‖t‖ ^ e) := by
    have := mul_le_mul_of_nonneg_left (section7_face_rpow_smul_le (t := t) hτ0 hτ1 he) hK
    linarith
  have hR1 : θ / 4 * ‖τ • t‖ ≤ τ * (θ / 4) := by rw [hτt]; nlinarith
  have hη2 : 2 * η = τ * (θ / 8) := by rw [hηdef]; ring
  have key : |A (m / 2) t - fderiv ℝ g 0 t| ≤ K * ‖t‖ ^ e + θ / 8 + θ / 4 := by
    have hab : τ * |A (m / 2) t - fderiv ℝ g 0 t| ≤ τ * (K * ‖t‖ ^ e + θ / 8 + θ / 4) := by
      rw [← abs_of_pos hτ0, ← abs_mul, abs_of_pos hτ0]
      refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith
    exact le_of_mul_le_mul_left hab hτ0
  have k2 := abs_le.mp key
  have hA := abs_le.mp (hAbd (m / 2) hδ (by linarith) t)
  constructor
  · refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith
  · refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith

/-- The limit `δ → 0`: derivative bound and Taylor bound for `g`. -/
theorem section7_face_limit {g : E → ℝ} (hg : DifferentiableAt ℝ g 0)
    {G A : ℝ → E → ℝ} {K M δ₀ e : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (he : 1 ≤ e) (hδ₀ : 0 < δ₀)
    (hAsmul : ∀ (δ τ : ℝ) (x : E), A δ (τ • x) = τ * A δ x)
    (hAbd : ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ x : E, |A δ x| ≤ M * ‖x‖)
    (hTay : ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ x : E, ‖x‖ < 1 / 2 →
      |G δ x - G δ 0 - A δ x| ≤ K * ‖x‖ ^ e)
    (hlim : ∀ x : E, ‖x‖ < 1 / 2 → ∀ η : ℝ, 0 < η → ∃ δ₁ : ℝ, 0 < δ₁ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₁ → |G δ x - g x| ≤ η) :
    ‖fderiv ℝ g 0‖ ≤ M + K ∧
      ∀ t : E, ‖t‖ < 1 / 2 → |g t - g 0 - fderiv ℝ g 0 t| ≤ 2 * K * ‖t‖ ^ e := by
  constructor
  · refine ContinuousLinearMap.opNorm_le_of_ball (ε := 1 / 2) (by norm_num) (by linarith)
      fun x hx => ?_
    rw [mem_ball_zero_iff] at hx
    have hxe : ‖x‖ ^ e ≤ ‖x‖ := by
      calc ‖x‖ ^ e ≤ ‖x‖ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (by linarith) zero_le_one he
        _ = ‖x‖ := Real.rpow_one _
    have hKx := mul_le_mul_of_nonneg_left hxe hK
    rw [Real.norm_eq_abs]
    refine section7_face_le_of_forall_pos fun θ hθ => ?_
    have := (section7_face_limit_point hg hK he hδ₀ hAsmul hAbd hTay hlim hx hθ).2
    nlinarith
  · intro t ht
    exact section7_face_le_of_forall_pos fun θ hθ =>
      (section7_face_limit_point hg hK he hδ₀ hAsmul hAbd hTay hlim ht hθ).1

end PaperFormalization.Internal

end
