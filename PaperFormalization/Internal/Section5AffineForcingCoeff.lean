module

public import PaperFormalization.Internal.NormCharacterization
public import PaperFormalization.Frozen.Section5AffineCoefficients
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Bounds on the affine coefficients (Section 5)

The tangential coefficient is bounded by `K / (k₀ |μγ-1|)` (zero in the critical case) and the
normal coefficient by `K / γ`, uniformly in `ε`. -/

set_option autoImplicit false

public section

open PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section5_af_linear {d : ℕ} (v0 v1 b t : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (h : v0 + v1 + c • b = 0) :
    inner ℝ v0 t + inner ℝ v1 t + c * inner ℝ b t = 0 := by
  have := congrArg (fun w => inner ℝ w t) h
  simpa [inner_add_left, real_inner_smul_left] using this

theorem section5_af_coeff_bounds (d : ℕ) (ε μ γ K k₀ : ℝ) (hε : 0 < ε) (hμ : 0 < μ)
    (hγ : 0 < γ) (hK : 0 ≤ K) (hk₀ : 0 < k₀)
    (g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) (hg : ∀ i, DifferentiableAt ℝ (g i) 0)
    (h0 : ∀ i, |g i 0| ≤ K) (hd : ∀ i, ‖fderiv ℝ (g i) 0‖ ≤ K / k₀) :
    ‖(section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.1‖ ≤ K / (k₀ * |μ * γ - 1|) ∧
      |(section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.2| ≤ K / γ := by
  constructor
  · dsimp only [section5AffineCoefficients]
    by_cases hc : μ * γ = 1
    · simp [hc]
    · simp only [hc, ↓reduceIte, norm_smul]
      have hx : 0 < |μ * γ - 1| := abs_pos.2 (sub_ne_zero.2 hc)
      have hv : ‖gradient (g 0) 0 + gradient (g 1) 0‖ ≤ 2 * (K / k₀) := by
        refine (norm_add_le _ _).trans ?_
        rw [← fderiv_norm_eq_gradient_norm, ← fderiv_norm_eq_gradient_norm]
        linarith [hd 0, hd 1]
      have hn : ‖(-1 / (2 * (μ * γ - 1)) : ℝ)‖ = 1 / (2 * |μ * γ - 1|) := by
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_mul, abs_two]
      rw [hn]
      calc 1 / (2 * |μ * γ - 1|) * ‖gradient (g 0) 0 + gradient (g 1) 0‖
          ≤ 1 / (2 * |μ * γ - 1|) * (2 * (K / k₀)) :=
            mul_le_mul_of_nonneg_left hv (by positivity)
        _ = K / (k₀ * |μ * γ - 1|) := by field_simp
  · dsimp only [section5AffineCoefficients]
    have hden : 0 < 2 * γ + ε := by linarith
    rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden hγ]
    have := abs_sub (g 0 0) (g 1 0)
    nlinarith [h0 0, h0 1, abs_nonneg (g 0 0 - g 1 0)]

end PaperFormalization.Internal

end
