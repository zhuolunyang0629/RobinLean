module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import PaperFormalization.Providers.CriticalRadialODE

set_option autoImplicit false

open scoped ContDiff

public section

namespace PaperFormalization

theorem critical_radial_ode_identity_solution_unique
    (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    let L : (ℝ → ℝ) → ℝ → ℝ := fun f r =>
      deriv (deriv f) r +
        (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv f r -
        (((n : ℝ) - 2) / r ^ 2 + 2 * (1 / (ε + r ^ 2))) * f r
    let h : ℝ → ℝ := fun r => r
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
      Set.EqOn k h (Set.Icc 0 (1 / 2 : ℝ))) := by
  exact Providers.critical_radial_ode_result n hn ε hε

end PaperFormalization
