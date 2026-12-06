module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperFormalization.Providers.RadialODE

set_option autoImplicit false

open scoped ContDiff

public section

namespace PaperFormalization

theorem exists_unique_radial_ode_solution_with_bounds
    (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ γ : ℝ, 1 < γ →
        let α : ℝ :=
          (-((n : ℝ) - 1) +
            Real.sqrt (((n : ℝ) - 1) ^ 2 +
              4 * ((n : ℝ) - 2 + 2 / γ))) / 2
        let L : (ℝ → ℝ) → ℝ → ℝ := fun f r =>
          deriv (deriv f) r +
            (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv f r -
            (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * f r
        ∃ h : ℝ → ℝ,
          ContinuousOn h (Set.Icc 0 (1 / 2 : ℝ)) ∧
          ContDiffOn ℝ ∞ h (Set.Ioc 0 (1 / 2 : ℝ)) ∧
          (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ), L h r = 0) ∧
          h 0 = 0 ∧
          h (1 / 2) = 1 / 2 ∧
          (∀ k : ℝ → ℝ,
            ContinuousOn k (Set.Icc 0 (1 / 2 : ℝ)) →
            ContDiffOn ℝ ∞ k (Set.Ioc 0 (1 / 2 : ℝ)) →
            (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ), L k r = 0) →
            k 0 = 0 →
            k (1 / 2) = 1 / 2 →
            Set.EqOn k h (Set.Icc 0 (1 / 2 : ℝ))) ∧
          (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ),
            r < h r ∧ h r < min (C * r) (Real.rpow r α)) ∧
          StrictMonoOn h (Set.Icc 0 (1 / 2 : ℝ)) := by
  exact Providers.radial_ode_result n hn ε hε

end PaperFormalization
