module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperFormalization.Providers.RadialODEBounds

set_option autoImplicit false

open scoped ContDiff

public section

namespace PaperFormalization

theorem radial_ode_solution_lower_barrier_and_two_sided_bounds
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ ε : ℝ, 0 < ε →
        ∀ γ : ℝ, 1 < γ →
          let α : ℝ :=
            (-((n : ℝ) - 1) +
              Real.sqrt (((n : ℝ) - 1) ^ 2 +
                4 * ((n : ℝ) - 2 + 2 / γ))) / 2
          let L : (ℝ → ℝ) → ℝ → ℝ := fun f r =>
            deriv (deriv f) r +
              (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv f r -
              (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * f r
          ∀ h : ℝ → ℝ,
            ContinuousOn h (Set.Icc 0 (1 / 2 : ℝ)) →
            ContDiffOn ℝ ∞ h (Set.Ioc 0 (1 / 2 : ℝ)) →
            (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ), L h r = 0) →
            h 0 = 0 →
            h (1 / 2) = 1 / 2 →
            (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ),
              Real.rpow 2 (α - 1) *
                max (Real.rpow r α - Real.rpow (2 * Real.sqrt ε) α) 0 < h r) ∧
            (ε < (1 / 4 : ℝ) →
              ∀ r ∈ Set.Ioo 0 (min (1 / 2 : ℝ) (4 * Real.sqrt ε)),
                C₁ * Real.rpow ε ((α - 1) / 2) * r ≤ h r ∧
                h r ≤ C₂ * Real.rpow ε ((α - 1) / 2) * r) := by
  exact Providers.radial_ode_bounds_result n hn

end PaperFormalization
