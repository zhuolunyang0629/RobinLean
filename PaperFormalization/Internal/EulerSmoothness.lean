module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperFormalization.Internal.EulerDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Smoothness of an Euler integral in its parameter

Finite-order induction is simultaneous in the first weight exponent and the
nonpositive affine-factor exponent. Each derivative is a constant multiple of
the same literal integral with shifted exponents. No endpoint continuity of the
weight or chosen ODE solution is part of this statement.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff Topology Filter

namespace PaperFormalization.Internal

/-- The literal Euler integral is smooth wherever its affine base is positive
throughout the unit interval. -/
theorem contDiffOn_integral_eulerKernel
    (a b p : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hp : p ≤ 0) :
    ContDiffOn ℝ ∞
      (fun x : ℝ => ∫ t in (0 : ℝ)..1,
        Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
          Real.rpow (1 + x * t) p)
      (Ioi (-1 : ℝ)) := by
  have hfinite : ∀ m : ℕ, ∀ b p : ℝ, 1 ≤ b → p ≤ 0 →
      ContDiffOn ℝ m
        (fun x : ℝ => ∫ t in (0 : ℝ)..1,
          Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
            Real.rpow (1 + x * t) p)
        (Ioi (-1 : ℝ)) := by
    intro m
    induction m with
    | zero =>
        intro b p hb hp
        rw [Nat.cast_zero, contDiffOn_zero]
        intro x hx
        exact (hasDerivAt_integral_eulerKernel a b p x ha hb hp hx).continuousAt.continuousWithinAt
    | succ m ih =>
        intro b p hb hp
        rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          exact (hasDerivAt_integral_eulerKernel a b p x ha hb hp hx).differentiableAt.differentiableWithinAt
        · intro hm
          exact False.elim (WithTop.natCast_ne_top m hm)
        · have hb' : 1 ≤ b + 1 := hb.trans (le_add_of_nonneg_right zero_le_one)
          have hp' : p - 1 ≤ 0 := (sub_le_self p zero_le_one).trans hp
          have hshift := ih (b + 1) (p - 1) hb' hp'
          have hmul : ContDiffOn ℝ (m : ℕ∞ω)
              (fun x : ℝ => p * ∫ t in (0 : ℝ)..1,
                Real.rpow t b * Real.rpow (1 - t) (a - 1) *
                  Real.rpow (1 + x * t) (p - 1))
              (Ioi (-1 : ℝ)) := by
            simpa only [add_sub_cancel_right] using
              (contDiffOn_const (c := p)).mul hshift
          apply hmul.congr
          intro x hx
          exact (hasDerivAt_integral_eulerKernel a b p x ha hb hp hx).deriv
  exact contDiffOn_infty.2 (fun m => hfinite m b p hb hp)

/-- The actual second parameter derivative has the twice-shifted Euler kernel.
The first derivative formula is transferred on an open neighborhood of the point. -/
theorem deriv2_integral_eulerKernel
    (a b p x : ℝ) (ha : 0 < a) (hb : 1 ≤ b)
    (hp : p ≤ 0) (hx : -1 < x) :
    deriv (deriv (fun z : ℝ => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
        Real.rpow (1 + z * t) p)) x =
      p * (p - 1) * ∫ t in (0 : ℝ)..1,
        Real.rpow t (b + 1) * Real.rpow (1 - t) (a - 1) *
          Real.rpow (1 + x * t) (p - 2) := by
  let F : ℝ → ℝ := fun z => ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + z * t) p
  let G : ℝ → ℝ := fun z => p * ∫ t in (0 : ℝ)..1,
    Real.rpow t b * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + z * t) (p - 1)
  have hb' : 1 ≤ b + 1 := hb.trans (le_add_of_nonneg_right zero_le_one)
  have hp' : p - 1 ≤ 0 := (sub_le_self p zero_le_one).trans hp
  have hexp : p - 1 - 1 = p - 2 := by ring
  have hfirst : deriv F =ᶠ[𝓝 x] G := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact (hasDerivAt_integral_eulerKernel a b p z ha hb hp hz).deriv
  have hshift : HasDerivAt G
      (p * ((p - 1) * ∫ t in (0 : ℝ)..1,
        Real.rpow t (b + 1) * Real.rpow (1 - t) (a - 1) *
          Real.rpow (1 + x * t) (p - 2))) x := by
    simpa only [G, add_sub_cancel_right, hexp] using
      (hasDerivAt_integral_eulerKernel a (b + 1) (p - 1) x ha hb' hp' hx).const_mul p
  have hsecond := hshift.congr_of_eventuallyEq hfirst
  simpa only [F, mul_assoc] using hsecond.deriv

end PaperFormalization.Internal
