module

public import PaperFormalization.Internal.Section6ZeroModeStatement
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Internal.Section6ZeroModeComparison
public import PaperFormalization.Internal.Section5HomogeneousRepLowDimOne
public import PaperFormalization.Internal.Section5SphericalMeanODEUnconditional
public import PaperFormalization.Internal.Section5ZeroModeOfGT811Smooth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! # Lemma 6.1 (two-dimensional zero-mode decay): proof

With `n = 2` the reduced problem lives on `B_{R₀} ⊂ ℝ¹`.
* Regularity: the input-free dimension-one homogeneous representative `section5_a01_dim_one` gives a smooth representative `v`
  (no GT 8.11 premise).
* Radial ODE: the Section 5 spherical-mean ODE `section5_spherical_mean_ode` at `d = 1` for the pullback mean `V`
  (`V 0 = v 0`, `V' 0 = 0`).
* Exponent: `α = (√(1 + 8/γ) - 1) / 2 > 0` and `α² + α = 2 / γ`, so `a = min α 1` satisfies
  `0 < a ≤ 1`, `a² + a ≤ 2 / γ`.
* Decay: the power-barrier comparison `section6_radial_power_comparison`, then spherical averaging.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The exponent of Lemma 6.1 at `n = 2`: `α > 0` and `α² + α = 2 / γ`. -/
theorem section6_zero_mode_exponent (γ : ℝ) (hγ : 0 < γ) :
    let α := (-(((2 : ℕ) : ℝ) - 1) +
      Real.sqrt ((((2 : ℕ) : ℝ) - 1) ^ 2 + 4 * (((2 : ℕ) : ℝ) - 2 + 2 / γ))) / 2
    0 < α ∧ α ^ 2 + α = 2 / γ := by
  intro α
  have h8 : 0 < 8 / γ := by positivity
  have hin : (((2 : ℕ) : ℝ) - 1) ^ 2 + 4 * (((2 : ℕ) : ℝ) - 2 + 2 / γ) = 1 + 8 / γ := by
    push_cast
    ring
  have hαdef : α = (Real.sqrt (1 + 8 / γ) - 1) / 2 := by
    change (-(((2 : ℕ) : ℝ) - 1) +
      Real.sqrt ((((2 : ℕ) : ℝ) - 1) ^ 2 + 4 * (((2 : ℕ) : ℝ) - 2 + 2 / γ))) / 2 = _
    rw [hin]
    push_cast
    ring
  have hS2 : Real.sqrt (1 + 8 / γ) ^ 2 = 1 + 8 / γ := Real.sq_sqrt (by linarith)
  have hS0 : 0 ≤ Real.sqrt (1 + 8 / γ) := Real.sqrt_nonneg _
  have hS1 : 1 < Real.sqrt (1 + 8 / γ) := by nlinarith
  rw [hαdef]
  exact ⟨by linarith, by linear_combination (1 / 4 : ℝ) * hS2⟩

/-- Lemma 6.1 (statement `section6_zero_mode_2d_statement`). -/
theorem section6_zero_mode_2d : section6_zero_mode_2d_statement := by
  unfold section6_zero_mode_2d_statement
  intro n hn R₀ ε γ hR₀ hε hγ B u hu
  subst hn
  have hreg := section5_a01_dim_one R₀ ε γ hR₀ hε hγ u hu
  obtain ⟨v, hv, hae⟩ := hreg
  refine ⟨v, hv, hae, ?_⟩
  intro hd ρ R hρ hR hρR hRR α
  have hodeAll := section5_spherical_mean_ode (2 - 1) hd R₀ ε γ hR₀ hε hγ u v hu hv hae
  obtain ⟨hVreg, hV0, hV0', hode⟩ := hodeAll
  have hαpos : 0 < α := (section6_zero_mode_exponent γ hγ).1
  have hαq : α ^ 2 + α = 2 / γ := (section6_zero_mode_exponent γ hγ).2
  have ha0 : 0 < min α 1 := lt_min hαpos one_pos
  have ha1 : min α 1 ≤ 1 := min_le_right _ _
  have hsq : min α 1 ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ ha0.le (min_le_left _ _) 2
  have hquad : min α 1 ^ 2 + min α 1 ≤ 2 / γ := by
    have := min_le_left α 1
    linarith
  rw [section5_sphere_average_scaling (2 - 1) hd ρ hρ v,
    section5_sphere_average_scaling (2 - 1) hd R hR v, ← hV0]
  exact section6_radial_power_comparison (2 - 1) rfl R₀ ε γ (min α 1) hR₀ hε hγ ha0 ha1 hquad
    _ hVreg hV0' hode ρ R hρ hρR hRR

end PaperFormalization.Internal

end
