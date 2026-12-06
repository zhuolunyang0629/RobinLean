module

public import Mathlib.Analysis.Real.Sqrt
import PaperFormalization.Providers.AlphaZero

set_option autoImplicit false

public section

namespace PaperFormalization

theorem alpha0_pos_le_and_eq_iff_and_lt_one_iff
    (n : ℕ) (hn : 2 ≤ n)
    (γ μ : ℝ) (hγ : 0 < γ) (hμ : 0 < μ) :
    let α : ℝ :=
      (-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 +
          4 * ((n : ℝ) - 2 + 2 / (μ * γ)))) / 2
    let α₀ : ℝ :=
      (-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γ))) / 2
    0 < α₀ ∧
      α₀ ≤ α ∧
      (α₀ = α ↔ n = 2) ∧
      (α₀ < 1 ↔ 2 / ((n : ℝ) * μ) < γ) := by
  exact PaperFormalization.Providers.alpha0_result n hn γ μ hγ hμ

end PaperFormalization
