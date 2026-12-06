module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperFormalization.Internal.EulerKernel
import PaperFormalization.Internal.EulerBounds
import PaperFormalization.Internal.EulerSigns
import PaperFormalization.Internal.RadialEulerCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum

/-! # Elementary properties of the explicitly normalized Euler witness

The normalization denominator is proved positive from the literal integral.
No source solution is chosen and no equation or estimate is assumed.
-/

set_option autoImplicit false
public section
open MeasureTheory Set
open scoped ContDiff
namespace PaperFormalization.Internal

/-- The literal normalized radial integral is smooth and has both required endpoint values. -/
theorem normalized_radial_eulerKernel_contDiff_and_endpoints
    (a b p ε : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hp : p ≤ 0) (hε : 0 < ε) :
    let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) p
    let D : ℝ := Y ((1 / 2 : ℝ) ^ 2 / ε)
    let h : ℝ → ℝ := fun r => r * Y (r ^ 2 / ε) / D
    ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ h (1 / 2) = 1 / 2 := by
  let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) p
  let D : ℝ := Y ((1 / 2 : ℝ) ^ 2 / ε)
  let h : ℝ → ℝ := fun r => r * Y (r ^ 2 / ε) / D
  change ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ h (1 / 2) = 1 / 2
  have hx : -1 < (1 / 2 : ℝ) ^ 2 / ε :=
    lt_of_lt_of_le (by norm_num) (div_nonneg (sq_nonneg _) hε.le)
  have hD : 0 < D := integral_eulerKernel_pos a b _ p ha hb hx
  refine ⟨(contDiff_radial_eulerKernel a b p ε ha hb hp hε).div_const D, ?_, ?_⟩
  · simp only [h, zero_mul, zero_div]
  · change (1 / 2 : ℝ) * D / D = 1 / 2
    exact mul_div_cancel_right₀ _ hD.ne'

/-- Inside the normalization interval the literal normalized integral strictly exceeds r. -/
theorem lt_normalized_radial_eulerKernel
    (a b p ε r : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hp : p < 0)
    (hε : 0 < ε) (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) :
    let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) p
    r < r * Y (r ^ 2 / ε) / Y ((1 / 2 : ℝ) ^ 2 / ε) := by
  let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) p
  change r < r * Y (r ^ 2 / ε) / Y ((1 / 2 : ℝ) ^ 2 / ε)
  have hx : -1 < r ^ 2 / ε :=
    lt_of_lt_of_le (by norm_num) (div_nonneg (sq_nonneg _) hε.le)
  have hR : -1 < (1 / 2 : ℝ) ^ 2 / ε :=
    lt_of_lt_of_le (by norm_num) (div_nonneg (sq_nonneg _) hε.le)
  have hD : 0 < Y ((1 / 2 : ℝ) ^ 2 / ε) :=
    integral_eulerKernel_pos a b _ p ha hb hR
  have hsq : r ^ 2 < (1 / 2 : ℝ) ^ 2 :=
    (sq_lt_sq₀ hr.1.le (by norm_num)).2 hr.2
  have harg : r ^ 2 / ε < (1 / 2 : ℝ) ^ 2 / ε :=
    div_lt_div_of_pos_right hsq hε
  have hanti : StrictAntiOn Y (Ioi (-1 : ℝ)) :=
    strictAntiOn_integral_eulerKernel a b p ha hb hp
  have hY : Y ((1 / 2 : ℝ) ^ 2 / ε) < Y (r ^ 2 / ε) := hanti hx hR harg
  exact (lt_div_iff₀ hD).2 (mul_lt_mul_of_pos_left hY hr.1)

/-- The normalized literal radial integral is strictly increasing when its linear coefficient
is nonnegative. The denominator is the same positive endpoint integral throughout. -/
theorem strictMono_normalized_radial_eulerKernel
    (a b p ε : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hp : p ≤ 0)
    (hcoeff : 0 ≤ 1 + 2 * p) (hε : 0 < ε) :
    let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) p
    let D : ℝ := Y ((1 / 2 : ℝ) ^ 2 / ε)
    StrictMono (fun r : ℝ => r * Y (r ^ 2 / ε) / D) := by
  let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) p
  let D : ℝ := Y ((1 / 2 : ℝ) ^ 2 / ε)
  change StrictMono (fun r : ℝ => r * Y (r ^ 2 / ε) / D)
  have hR : -1 < (1 / 2 : ℝ) ^ 2 / ε :=
    lt_of_lt_of_le (by norm_num) (div_nonneg (sq_nonneg _) hε.le)
  have hD : 0 < D := integral_eulerKernel_pos a b _ p ha hb hR
  apply strictMono_of_deriv_pos
  intro r
  have hx : 0 ≤ r ^ 2 / ε := div_nonneg (sq_nonneg r) hε.le
  have hd := (hasDerivAt_radial_eulerKernel a b p ε r ha hb hp hε).div_const D
  rw [hd.deriv]
  exact div_pos (integral_eulerKernel_add_two_mul_deriv_pos a b p _ ha hb hp hcoeff hx) hD

end PaperFormalization.Internal
