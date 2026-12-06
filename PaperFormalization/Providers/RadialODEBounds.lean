module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperFormalization.Frozen.RadialODE
import PaperFormalization.Internal.EulerParameters
import PaperFormalization.Internal.RadialLowerBarrier
import PaperFormalization.Internal.NormalizedEulerCutoffUpper
import PaperFormalization.Internal.NormalizedEulerInnerLower
import PaperFormalization.Internal.NormalizedEulerIdentification
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Assembly of the corrected radial lower barrier and two-sided bounds

The constants are chosen before the scale, bonding parameter, and solution.
The first barrier retains every positive scale; only the two-sided conclusion
uses the quarter cutoff. All auxiliary solution facts are derived.
-/

set_option autoImplicit false

open scoped ContDiff

public section

namespace PaperFormalization.Providers

open MeasureTheory Set Internal

theorem radial_ode_bounds_result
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
  let C₁ : ℝ := 1 / (4 * Real.rpow 2 (((n : ℝ) + 1) / 2) * Real.sqrt 17)
  refine ⟨C₁, 1, ?_, zero_lt_one, ?_⟩
  · exact one_div_pos.mpr
      (mul_pos
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
        (Real.sqrt_pos.mpr (by norm_num)))
  intro ε hε γ hγ
  dsimp only
  intro h hcont hsmooth hode hzero hhalf
  let α : ℝ :=
    (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 +
        4 * ((n : ℝ) - 2 + 2 / γ))) / 2
  change
    (∀ r ∈ Ioo 0 (1 / 2 : ℝ),
      Real.rpow 2 (α - 1) *
        max (Real.rpow r α - Real.rpow (2 * Real.sqrt ε) α) 0 < h r) ∧
    (ε < (1 / 4 : ℝ) →
      ∀ r ∈ Ioo 0 (min (1 / 2 : ℝ) (4 * Real.sqrt ε)),
        C₁ * Real.rpow ε ((α - 1) / 2) * r ≤ h r ∧
        h r ≤ 1 * Real.rpow ε ((α - 1) / 2) * r)
  have hpos : ∀ r ∈ Ioo 0 (1 / 2 : ℝ), 0 < h r := by
    obtain ⟨_, _, hfamily⟩ :=
      PaperFormalization.exists_unique_radial_ode_solution_with_bounds n hn ε hε
    obtain ⟨k, _, _, _, _, _, huniq, hbounds, _⟩ := hfamily γ hγ
    have heq : EqOn h k (Icc 0 (1 / 2 : ℝ)) :=
      huniq h hcont hsmooth hode hzero hhalf
    intro r hr
    rw [heq ⟨hr.1.le, hr.2.le⟩]
    exact hr.1.trans (hbounds r hr).1
  refine ⟨?_, ?_⟩
  · exact radial_lower_barrier_of_solution_and_pos
      n hn ε γ hε hγ h hcont hsmooth hode hzero hhalf hpos
  · intro hεsmall r hr
    let a : ℝ := (1 - α) / 2
    let b : ℝ := ((n : ℝ) + α) / 2
    let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) (-a)
    let D : ℝ := Y ((1 / 2 : ℝ) ^ 2 / ε)
    let hE : ℝ → ℝ := fun s => s * Y (s ^ 2 / ε) / D
    have hparams : 0 < a ∧ a < 1 / 2 ∧ 1 < b ∧
        a + b = ((n : ℝ) + 1) / 2 ∧ a * b = (1 - 1 / γ) / 2 :=
      euler_parameters_pos_and_identities n hn γ hγ
    obtain ⟨ha, ha_half, hb, hsum, _⟩ := hparams
    have hexponent : -a = (α - 1) / 2 := by
      dsimp only [a]
      ring
    have heq : EqOn h hE (Icc 0 (1 / 2 : ℝ)) :=
      eqOn_normalized_radial_eulerKernel_of_solution
        n hn ε γ hε hγ h hcont hsmooth hode hzero hhalf
    have hrhalf : r < (1 / 2 : ℝ) := hr.2.trans_le (min_le_left _ _)
    have hrinner : r < 4 * Real.sqrt ε := hr.2.trans_le (min_le_right _ _)
    rw [heq ⟨hr.1.le, hrhalf.le⟩]
    constructor
    · have hlower :
          (1 / (4 * Real.rpow 2 (a + b) * Real.sqrt 17)) * Real.rpow ε (-a) * r ≤ hE r :=
        normalized_eulerKernel_inner_lower a b ε r ha ha_half hb.le hε hr.1 hrinner
      simpa only [C₁, hsum, hexponent] using hlower
    · have hupper : hE r ≤ Real.rpow ε (-a) * r :=
        normalized_eulerKernel_le_epsilon_rpow_mul a b ε r ha hb.le hε hεsmall hr.1
      simpa only [hexponent, one_mul] using hupper

end PaperFormalization.Providers
