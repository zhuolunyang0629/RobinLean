module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Theorem 1.4: exponent arithmetic at `n = 2`

At `n = 2` the exponent `α₀` of (alpha_n) (Theorem 1.5, the general iteration and its step) equals `α` of (alpha_new)
(Theorem 1.1/1.4); the mesh arithmetic of the critical case at `n = 2` (`τ = 1/(N+2)`, steps `s_j = 1/2 − jτ/2`, `j ≤ N`). -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- At `n = 2`, `α₀ = α`. -/
theorem section6_alpha0_eq_alpha_of_two {n : ℕ} (hn₂ : n = 2) (μγ : ℝ) :
    (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / μγ)) / 2 =
      (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / μγ))) / 2 := by
  subst hn₂
  have h : (8 : ℝ) / μγ = 4 * (((2 : ℕ) : ℝ) - 2 + 2 / μγ) := by push_cast; ring
  rw [h]

/-- The mesh of the critical case at `n = 2`: `τ = 1/(N+2)` with `2τ ≤ σ`. -/
theorem section6_crit2_mesh {σ : ℝ} (hσ : 0 < σ) :
    ∃ (N : ℕ) (τ : ℝ), 0 < τ ∧ ((N : ℝ) + 2) * τ = 1 ∧ 2 * τ ≤ σ ∧ τ ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / σ)
  have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : 2 < (N : ℝ) * σ := by rwa [div_lt_iff₀ hσ] at hN
  have hτ0 : (0 : ℝ) < 1 / ((N : ℝ) + 2) := by positivity
  have hNτ : ((N : ℝ) + 2) * (1 / ((N : ℝ) + 2)) = 1 := mul_one_div_cancel hN2.ne'
  have hNτ0 : 0 ≤ (N : ℝ) * (1 / ((N : ℝ) + 2)) := mul_nonneg hN0 hτ0.le
  refine ⟨N, 1 / ((N : ℝ) + 2), hτ0, hNτ, ?_, by linarith⟩
  have e : 2 * (1 / ((N : ℝ) + 2)) = 2 / ((N : ℝ) + 2) := by ring
  rw [e, div_le_iff₀ hN2]
  nlinarith

/-- Mesh arithmetic of a step of the critical case at `n = 2` `j ≤ N` (`(N+2)τ = 1`): `0 ≤ s_j ≤ 1/2`, `τ ≤ 2 s_j`, and the gap
`τ ≤ |p_j − 1|` of `p_j = 1 + τ − 2 s_j = (j+1)τ` to `1`. -/
theorem section6_crit2_step_arith {τ : ℝ} {N j : ℕ} (hτ : 0 < τ) (hNτ : ((N : ℝ) + 2) * τ = 1)
    (hj : j ≤ N) :
    0 ≤ (1 / 2 : ℝ) - (j : ℝ) * τ / 2 ∧ (1 / 2 : ℝ) - (j : ℝ) * τ / 2 ≤ 1 / 2 ∧
      τ ≤ 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2) ∧
      τ ≤ |1 + τ - 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2) - 1| := by
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjτ : (j : ℝ) * τ ≤ (N : ℝ) * τ := mul_le_mul_of_nonneg_right hjN hτ.le
  have hj0τ : 0 ≤ (j : ℝ) * τ := mul_nonneg hj0 hτ.le
  have hNτ' : (N : ℝ) * τ + 2 * τ = 1 := by linear_combination hNτ
  have e : 1 + τ - 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2) - 1 = (j : ℝ) * τ + τ - 1 := by ring
  rw [e, abs_of_nonpos (by linarith)]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The last step of the critical case at `n = 2`: `(N+1)τ < 1` and `s_{N+1} = τ/2`. -/
theorem section6_crit2_last {τ : ℝ} {N : ℕ} (hτ : 0 < τ) (hNτ : ((N : ℝ) + 2) * τ = 1) :
    ((N + 1 : ℕ) : ℝ) * τ < 1 ∧ (1 / 2 : ℝ) - ((N + 1 : ℕ) : ℝ) * τ / 2 = τ / 2 := by
  have hNτ' : (N : ℝ) * τ + 2 * τ = 1 := by linear_combination hNτ
  push_cast
  constructor
  · linarith
  · linarith

end PaperFormalization.Internal

end
