module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperFormalization.Internal.EulerDerivative
import PaperFormalization.Internal.EulerSmoothness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Calculus of the literal radial Euler integral

The composition r ↦ r Y(r² / ε) is smooth on the whole real line and has
the explicit first and second derivatives from the product and chain rules.
No differential equation, boundary normalization, or chosen solution is used.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

/-- The literal radial Euler integral is smooth on the whole real line. -/
theorem contDiff_radial_eulerKernel
    (a b p ε : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hp : p ≤ 0) (hε : 0 < ε) :
    let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) p
    ContDiff ℝ ∞ (fun r : ℝ => r * Y (r ^ 2 / ε)) := by
  let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) p
  change ContDiff ℝ ∞ (fun r : ℝ => r * Y (r ^ 2 / ε))
  have hY : ContDiffOn ℝ ∞ Y (Ioi (-1 : ℝ)) :=
    contDiffOn_integral_eulerKernel a b p ha hb hp
  have hinner : ContDiff ℝ ∞ (fun r : ℝ => r ^ 2 / ε) :=
    (contDiff_id.pow 2).div_const ε
  apply contDiff_iff_contDiffAt.2
  intro r
  have hx : -1 < r ^ 2 / ε :=
    lt_of_lt_of_le (by norm_num) (div_nonneg (sq_nonneg r) hε.le)
  exact contDiffAt_id.mul
    ((hY.contDiffAt (Ioi_mem_nhds hx)).fun_comp r hinner.contDiffAt)

/-- The first radial derivative of the literal Euler integral, at every real radius. -/
theorem hasDerivAt_radial_eulerKernel
    (a b p ε r : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hp : p ≤ 0) (hε : 0 < ε) :
    let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) p
    let x : ℝ := r ^ 2 / ε
    HasDerivAt (fun s : ℝ => s * Y (s ^ 2 / ε))
      (Y x + 2 * x * deriv Y x) r := by
  let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) p
  change HasDerivAt (fun s : ℝ => s * Y (s ^ 2 / ε))
    (Y (r ^ 2 / ε) + 2 * (r ^ 2 / ε) * deriv Y (r ^ 2 / ε)) r
  have hx : -1 < r ^ 2 / ε :=
    lt_of_lt_of_le (by norm_num) (div_nonneg (sq_nonneg r) hε.le)
  have hY : HasDerivAt Y (deriv Y (r ^ 2 / ε)) (r ^ 2 / ε) :=
    (hasDerivAt_integral_eulerKernel a b p (r ^ 2 / ε) ha hb hp hx).differentiableAt.hasDerivAt
  have hinner : HasDerivAt (fun s : ℝ => s ^ 2 / ε) (2 * r / ε) r := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hasDerivAt_pow 2 r).div_const ε
  apply ((hasDerivAt_id r).mul (hY.comp r hinner)).congr_deriv
  simp only [Function.comp_apply, id_eq, one_mul]
  ring

/-- The actual second radial derivative of the literal Euler integral at every real radius. -/
theorem deriv2_radial_eulerKernel
    (a b p ε r : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hp : p ≤ 0) (hε : 0 < ε) :
    let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) p
    let x : ℝ := r ^ 2 / ε
    deriv (deriv (fun s : ℝ => s * Y (s ^ 2 / ε))) r =
      (6 * r / ε) * deriv Y x + (4 * r * x / ε) * deriv (deriv Y) x := by
  let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) p
  change deriv (deriv (fun s : ℝ => s * Y (s ^ 2 / ε))) r =
    (6 * r / ε) * deriv Y (r ^ 2 / ε) +
      (4 * r * (r ^ 2 / ε) / ε) * deriv (deriv Y) (r ^ 2 / ε)
  have hx : -1 < r ^ 2 / ε :=
    lt_of_lt_of_le (by norm_num) (div_nonneg (sq_nonneg r) hε.le)
  have hY : HasDerivAt Y (deriv Y (r ^ 2 / ε)) (r ^ 2 / ε) :=
    (hasDerivAt_integral_eulerKernel a b p (r ^ 2 / ε) ha hb hp hx).differentiableAt.hasDerivAt
  have hY_smooth : ContDiffOn ℝ ∞ Y (Ioi (-1 : ℝ)) :=
    contDiffOn_integral_eulerKernel a b p ha hb hp
  have hY'_smooth : ContDiffOn ℝ ∞ (deriv Y) (Ioi (-1 : ℝ)) :=
    (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 hY_smooth |>.2
  have hY' : HasDerivAt (deriv Y) (deriv (deriv Y) (r ^ 2 / ε)) (r ^ 2 / ε) :=
    ((hY'_smooth.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by decide)).hasDerivAt
  have hinner : HasDerivAt (fun s : ℝ => s ^ 2 / ε) (2 * r / ε) r := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hasDerivAt_pow 2 r).div_const ε
  have hfirst : deriv (fun s : ℝ => s * Y (s ^ 2 / ε)) =
      (fun s : ℝ => Y (s ^ 2 / ε) + 2 * (s ^ 2 / ε) * deriv Y (s ^ 2 / ε)) := by
    funext s
    exact (hasDerivAt_radial_eulerKernel a b p ε s ha hb hp hε).deriv
  have hsecond : HasDerivAt
      (fun s : ℝ => Y (s ^ 2 / ε) + 2 * (s ^ 2 / ε) * deriv Y (s ^ 2 / ε))
      ((6 * r / ε) * deriv Y (r ^ 2 / ε) +
        (4 * r * (r ^ 2 / ε) / ε) * deriv (deriv Y) (r ^ 2 / ε)) r := by
    apply ((hY.comp r hinner).add
      ((hinner.const_mul 2).mul (hY'.comp r hinner))).congr_deriv
    simp only [Function.comp_apply]
    ring
  rw [hfirst]
  exact hsecond.deriv

end PaperFormalization.Internal
