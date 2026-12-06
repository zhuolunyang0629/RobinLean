module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperFormalization.Internal.EulerParameters
import PaperFormalization.Internal.NormalizedEulerBasic
import PaperFormalization.Internal.NormalizedEulerODE
import PaperFormalization.Internal.RadialEulerAlgebra
import PaperFormalization.Internal.ODEUniqueness

/-!
# Identification with the literal normalized Euler integral

An arbitrary solution in the original interval class agrees with the explicit
Euler witness. All properties of that witness and all coefficient conditions
for interval uniqueness are supplied by proved ordinary helper statements.
No estimate, positivity, integrability, or existence premise is added.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped ContDiff

namespace PaperFormalization.Internal

/-- A normalized solution of the source radial equation agrees on the closed
interval with the literal normalized Euler integral with the source parameters. -/
theorem eqOn_normalized_radial_eulerKernel_of_solution
    (n : ℕ) (hn : 2 ≤ n) (ε γ : ℝ) (hε : 0 < ε) (hγ : 1 < γ)
    (h : ℝ → ℝ)
    (hcont : ContinuousOn h (Icc 0 (1 / 2 : ℝ)))
    (hsmooth : ContDiffOn ℝ ∞ h (Ioc 0 (1 / 2 : ℝ)))
    (hode : ∀ r ∈ Ioo 0 (1 / 2 : ℝ),
      deriv (deriv h) r +
        (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv h r -
        (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * h r = 0)
    (hzero : h 0 = 0) (hhalf : h (1 / 2) = 1 / 2) :
    let α : ℝ :=
      (-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 +
          4 * ((n : ℝ) - 2 + 2 / γ))) / 2
    let a : ℝ := (1 - α) / 2
    let b : ℝ := ((n : ℝ) + α) / 2
    let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) (-a)
    let D : ℝ := Y ((1 / 2 : ℝ) ^ 2 / ε)
    let hE : ℝ → ℝ := fun r => r * Y (r ^ 2 / ε) / D
    EqOn h hE (Icc 0 (1 / 2 : ℝ)) := by
  let α : ℝ :=
    (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 +
        4 * ((n : ℝ) - 2 + 2 / γ))) / 2
  let a : ℝ := (1 - α) / 2
  let b : ℝ := ((n : ℝ) + α) / 2
  let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) (-a)
  let D : ℝ := Y ((1 / 2 : ℝ) ^ 2 / ε)
  let hE : ℝ → ℝ := fun r => r * Y (r ^ 2 / ε) / D
  change EqOn h hE (Icc 0 (1 / 2 : ℝ))
  have hparams : 0 < a ∧ a < 1 / 2 ∧ 1 < b ∧
      a + b = ((n : ℝ) + 1) / 2 ∧ a * b = (1 - 1 / γ) / 2 :=
    euler_parameters_pos_and_identities n hn γ hγ
  obtain ⟨ha, _, hb, _, _⟩ := hparams
  have hp : -a ≤ 0 := neg_nonpos.mpr ha.le
  have hbasic : ContDiff ℝ ∞ hE ∧ hE 0 = 0 ∧ hE (1 / 2) = 1 / 2 :=
    normalized_radial_eulerKernel_contDiff_and_endpoints a b (-a) ε ha hb.le hp hε
  have hEode : ∀ r ∈ Ioo 0 (1 / 2 : ℝ),
      deriv (deriv hE) r +
        (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv hE r -
        (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * hE r = 0 := by
    intro r hr
    exact normalized_radial_eulerKernel_ode n hn γ ε r hγ hε hr.1
  exact eqOn_Icc_of_deriv2_add_mul_deriv_sub_mul_eq_zero
    0 (1 / 2 : ℝ) h hE
    (fun r => ((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2))
    (fun r => ((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2)))
    hcont hbasic.1.continuous.continuousOn
    (hsmooth.mono (fun _ hr => ⟨hr.1, hr.2.le⟩)) hbasic.1.contDiffOn
    (fun r _ => radial_ode_zeroth_coefficient_pos n hn γ ε r
      (zero_lt_one.trans hγ) hε)
    hode hEode (hzero.trans hbasic.2.1.symm) (hhalf.trans hbasic.2.2.symm)

end PaperFormalization.Internal
