module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! # Theorem 1.5, general step and iteration: the exponent `α₀`

`α₀(n, μγ) = (-(n-1) + √((n-1)² + 8/(μγ)))/2` is positive, and `α₀ < 1` at `μγ = 1` for `n ≥ 3`
(the two facts of SC used by the general step and the iteration). -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The exponent `α₀` of Theorem 1.5 is positive. -/
theorem section5_stepgen_alpha0_pos {nr μγ : ℝ} (hn : 2 ≤ nr) (hμγ : 0 < μγ) :
    0 < (-(nr - 1) + Real.sqrt ((nr - 1) ^ 2 + 8 / μγ)) / 2 := by
  have h1 : 0 ≤ nr - 1 := by linarith
  have h2 : 0 < 8 / μγ := div_pos (by norm_num) hμγ
  have h3 : (nr - 1) ^ 2 < (nr - 1) ^ 2 + 8 / μγ := by linarith
  have h4 : nr - 1 < Real.sqrt ((nr - 1) ^ 2 + 8 / μγ) := (Real.lt_sqrt h1).2 h3
  linarith

/-- `α₀ < 1` at `μγ = 1` when `n ≥ 3`. -/
theorem section5_iterg_alpha0_lt_one {nr μγ : ℝ} (hn : 3 ≤ nr) (hμγ : μγ = 1) :
    (-(nr - 1) + Real.sqrt ((nr - 1) ^ 2 + 8 / μγ)) / 2 < 1 := by
  rw [hμγ, div_one]
  have h1 : Real.sqrt ((nr - 1) ^ 2 + 8) < nr + 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith

end PaperFormalization.Internal

end
