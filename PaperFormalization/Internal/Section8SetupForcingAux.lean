module

public import PaperFormalization.Internal.Section8SetupStatements
public import PaperFormalization.Internal.Section5AffineForcingGraph
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Section 8 thin-regime setup: helpers for the datum forcing

* `section8_af_gamma_jet`: a `C¹` function on a ball with `‖DΓ‖ ≤ Λ` and `Λ`-Lipschitz `DΓ` satisfies
  `|Γ(t) − Γ(0)| ≤ Λ‖t‖` and `|Γ(t) − Γ(0) − DΓ(0)t| ≤ Λ‖t‖²`.
* `section8_inv_sub_le`: `|Q⁻¹ − P⁻¹| ≤ γ₀⁻²|Q − P|` for `P, Q ≥ γ₀ > 0`.
* `section8_af_G2_identity`: `−Σ Γᵢ⁻¹ sᵢ gNewᵢ = −(Σ Γᵢ⁻¹ sᵢ Xᵢ + (p₀ − p₁))` (the Robin shift cancels exactly). -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

theorem section8_af_gamma_jet {d : ℕ} {R Λ : ℝ} (hR : 0 < R) (Γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hc : ContDiffOn ℝ 1 Γ (Metric.ball 0 R))
    (hD : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ Γ t‖ ≤ Λ)
    (hL : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ Γ t - fderiv ℝ Γ t'‖ ≤ Λ * ‖t - t'‖) :
    ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      |Γ t - Γ 0| ≤ Λ * ‖t‖ ∧ |Γ t - Γ 0 - fderiv ℝ Γ 0 t| ≤ Λ * ‖t‖ ^ 2 := by
  intro t ht
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    Metric.mem_ball_self hR
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hD 0 h0)
  have hxR : ‖t‖ < R := mem_ball_zero_iff.1 ht
  have hsub : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖t‖,
      z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := fun z hz =>
    mem_ball_zero_iff.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hz) hxR)
  have hdiffΓ : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, DifferentiableAt ℝ Γ z := fun z hz =>
    (hc.differentiableOn (by norm_num)).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have ht0 : t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖t‖ := mem_closedBall_zero_iff.2 le_rfl
  have h00 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖t‖ :=
    Metric.mem_closedBall_self (norm_nonneg t)
  refine ⟨?_, ?_⟩
  · have hb : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖t‖, ‖fderiv ℝ Γ z‖ ≤ Λ :=
      fun z hz => hD z (hsub z hz)
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z hz => hdiffΓ z (hsub z hz)) hb
      (convex_closedBall _ _) h00 ht0
    rw [sub_zero, Real.norm_eq_abs] at this
    exact this
  · let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun s => Γ s - fderiv ℝ Γ 0 s
    have hdiff : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖t‖, DifferentiableAt ℝ φ z :=
      fun z hz => (hdiffΓ z (hsub z hz)).sub (fderiv ℝ Γ 0).differentiableAt
    have hb : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖t‖, ‖fderiv ℝ φ z‖ ≤ Λ * ‖t‖ := by
      intro z hz
      have hfd : fderiv ℝ φ z = fderiv ℝ Γ z - fderiv ℝ Γ 0 :=
        ((hdiffΓ z (hsub z hz)).hasFDerivAt.sub (fderiv ℝ Γ 0).hasFDerivAt).fderiv
      rw [hfd]
      have := hL z (hsub z hz) 0 h0
      rw [sub_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) hΛ)
    have := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hb (convex_closedBall _ _) h00 ht0
    simp only [φ, map_zero, sub_zero, Real.norm_eq_abs] at this
    calc |Γ t - Γ 0 - fderiv ℝ Γ 0 t| = |Γ t - fderiv ℝ Γ 0 t - Γ 0| := by ring_nf
      _ ≤ Λ * ‖t‖ * ‖t‖ := this
      _ = Λ * ‖t‖ ^ 2 := by ring

theorem section8_inv_sub_le {γ₀ P Q : ℝ} (hγ₀ : 0 < γ₀) (hP : γ₀ ≤ P) (hQ : γ₀ ≤ Q) :
    |Q⁻¹ - P⁻¹| ≤ γ₀⁻¹ * γ₀⁻¹ * |Q - P| := by
  have hP0 : 0 < P := hγ₀.trans_le hP
  have hQ0 : 0 < Q := hγ₀.trans_le hQ
  have e : Q⁻¹ - P⁻¹ = Q⁻¹ * P⁻¹ * (P - Q) := by field_simp
  rw [e, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hQ0), abs_of_pos (inv_pos.2 hP0), abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (inv_anti₀ hγ₀ hQ) (inv_anti₀ hγ₀ hP)
    (inv_pos.2 hP0).le (inv_nonneg.2 hγ₀.le)) (abs_nonneg _)

theorem section8_af_G2_identity (Q0 Q1 s0 s1 X0 X1 p0 p1 bn : ℝ) (h0 : Q0 ≠ 0) (h1 : Q1 ≠ 0)
    (hs0 : s0 ≠ 0) (hs1 : s1 ≠ 0) :
    -Q0⁻¹ * s0 * (X0 - Q0 * ((-p0 + bn) / s0)) - Q1⁻¹ * s1 * (X1 - Q1 * ((p1 - bn) / s1)) =
      -(Q0⁻¹ * s0 * X0 + Q1⁻¹ * s1 * X1 + (p0 - p1)) := by
  field_simp
  ring

/-- `|x * y| ≤ X * Y` from `|x| ≤ X`, `|y| ≤ Y`. -/
theorem section8_abs_mul_le {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

end PaperFormalization.Internal

end
