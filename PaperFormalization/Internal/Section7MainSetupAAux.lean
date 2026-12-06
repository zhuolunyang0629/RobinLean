module

public import PaperFormalization.Internal.Section7MainSetupAStatements
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Theorem 1.2, setup core: algebra for the composition

Gradient components and norms, the resonance Taylor combination, the tangential coefficient
`bT = −(a + b)/(2(γ − 1))` (norm and sign) and the bound of `V = v − ⟨bT, t⟩`. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal

namespace PaperFormalization.Internal

theorem section7_setupA_inner_gradient {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x t : EuclideanSpace ℝ (Fin d)) : inner ℝ (gradient f x) t = fderiv ℝ f x t := by
  unfold gradient
  exact InnerProductSpace.toDual_symm_apply

theorem section7_setupA_gradient_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    gradient f x j = fderiv ℝ f x (EuclideanSpace.single j 1) := by
  rw [← section7_setupA_inner_gradient, EuclideanSpace.inner_single_right]
  simp

theorem section7_setupA_norm_gradient {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.norm_map _

theorem section7_setupA_s_coord {d : ℕ} (g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d) :
    (gradient (g 0) 0 + gradient (g 1) 0) j =
      fderiv ℝ (g 0) 0 (EuclideanSpace.single j 1) + fderiv ℝ (g 1) 0 (EuclideanSpace.single j 1) := by
  rw [PiLp.add_apply, section7_setupA_gradient_apply, section7_setupA_gradient_apply]

/-- At resonance the identity `G̃₂ = −γ⁻¹ Σ (gᵢ(t) − gᵢ(0))` plus `γ⁻¹⟨s,t⟩`, `s = Σ ∇gᵢ(0)`, is a sum of
first-order Taylor remainders. -/
theorem section7_setupA_resonance_bound {d : ℕ} (g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) {γ KF : ℝ}
    {β β₅ : ℝ≥0} (hγ : γ = 1) (hKF : 0 ≤ KF) (hββ : β ≤ β₅) (t : EuclideanSpace ℝ (Fin d)) (ht : ‖t‖ ≤ 1)
    (hT : ∀ i, |g i t - g i 0 - fderiv ℝ (g i) 0 t| ≤ KF * ‖t‖ ^ (1 + (β₅ : ℝ))) :
    |-γ⁻¹ * (g 0 t - g 0 0 + g 1 t - g 1 0) + γ⁻¹ * inner ℝ (gradient (g 0) 0 + gradient (g 1) 0) t| ≤
      2 * KF * ‖t‖ ^ (1 + (β : ℝ)) := by
  subst hγ
  rw [inner_add_left, section7_setupA_inner_gradient, section7_setupA_inner_gradient]
  have hβ' : (β : ℝ) ≤ β₅ := NNReal.coe_le_coe.2 hββ
  have hp : ‖t‖ ^ (1 + (β₅ : ℝ)) ≤ ‖t‖ ^ (1 + (β : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg t) ht (by positivity) (by linarith)
  have e : -(1 : ℝ)⁻¹ * (g 0 t - g 0 0 + g 1 t - g 1 0) +
      (1 : ℝ)⁻¹ * (fderiv ℝ (g 0) 0 t + fderiv ℝ (g 1) 0 t) =
      -((g 0 t - g 0 0 - fderiv ℝ (g 0) 0 t) + (g 1 t - g 1 0 - fderiv ℝ (g 1) 0 t)) := by ring
  rw [e, abs_neg]
  have h2 := mul_le_mul_of_nonneg_left hp hKF
  calc _ ≤ |g 0 t - g 0 0 - fderiv ℝ (g 0) 0 t| + |g 1 t - g 1 0 - fderiv ℝ (g 1) 0 t| := abs_add_le _ _
    _ ≤ KF * ‖t‖ ^ (1 + (β₅ : ℝ)) + KF * ‖t‖ ^ (1 + (β₅ : ℝ)) := add_le_add (hT 0) (hT 1)
    _ ≤ 2 * KF * ‖t‖ ^ (1 + (β : ℝ)) := by linarith

theorem section7_setupA_bT_norm {d : ℕ} {γ KF : ℝ} (hγ1 : 1 ≤ γ) (a b : EuclideanSpace ℝ (Fin d))
    (ha : ‖a‖ ≤ KF) (hb : ‖b‖ ≤ KF) : ‖(-1 / (2 * (γ - 1))) • (a + b)‖ ≤ KF / (γ - 1) := by
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_one,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * (γ - 1))]
  have hab : ‖a + b‖ ≤ 2 * KF := (norm_add_le a b).trans (by linarith)
  rcases eq_or_lt_of_le hγ1 with h1 | h1
  · subst h1; simp
  · have hpos : 0 < γ - 1 := by linarith
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hpos]
    nlinarith [mul_nonneg (sub_nonneg.2 hab) hpos.le, norm_nonneg (a + b)]

theorem section7_setupA_bT_coord_nonpos {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (a b : EuclideanSpace ℝ (Fin d))
    (j : Fin d) (ha : 0 ≤ a j) (hb : 0 ≤ b j) : ((-1 / (2 * (γ - 1))) • (a + b)) j ≤ 0 := by
  rw [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  have hneg : -1 / (2 * (γ - 1)) < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
  nlinarith [add_nonneg ha hb]

theorem section7_setupA_V_bound {d : ℕ} {vx Kb : ℝ} (bT t : EuclideanSpace ℝ (Fin d)) (hv : |vx| ≤ 5)
    (hb : ‖bT‖ ≤ Kb) (ht : ‖t‖ ≤ 1) : |vx - inner ℝ bT t| ≤ 5 + Kb := by
  have h0 : ‖bT‖ * ‖t‖ ≤ ‖bT‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg bT)
  have h1 : |inner ℝ bT t| ≤ Kb := (abs_real_inner_le_norm bT t).trans (by linarith)
  have h2 := abs_add_le vx (-inner ℝ bT t)
  rw [abs_neg, ← sub_eq_add_neg] at h2
  linarith

end PaperFormalization.Internal

end
