module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperFormalization.Internal.EulerKernel
import PaperFormalization.Internal.EulerSigns
import PaperFormalization.Internal.RadialEulerCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict power bound for the normalized radial Euler integral

The literal radial integral divided by its positive normalizing mass is less
than the power with exponent `1 - 2 * a` on the open half-unit interval.
This is an internal integral theorem, with no chosen source solution.
-/

set_option autoImplicit false

public section

open MeasureTheory Set

namespace PaperFormalization.Internal

/-- The normalized literal radial Euler integral lies strictly below its
characteristic power at every radius in the open half-unit interval. -/
theorem normalized_radial_eulerKernel_lt_rpow
    (a b ε r : ℝ) (ha : 0 < a) (ha_half : a < 1 / 2) (hb : 1 ≤ b)
    (hε : 0 < ε) (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) :
    let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) (-a)
    r * Y (r ^ 2 / ε) / Y ((1 / 2 : ℝ) ^ 2 / ε) < Real.rpow r (1 - 2 * a) := by
  let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) (-a)
  let α : ℝ := 1 - 2 * a
  let R : ℝ := 1 / 2
  let D : ℝ := Y (R ^ 2 / ε)
  let g : ℝ → ℝ := fun s => (s * Y (s ^ 2 / ε)) * Real.rpow s (-α)
  change r * Y (r ^ 2 / ε) / D < Real.rpow r α
  have hα : α ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [α]
    constructor
    · linarith only [ha_half]
    · linarith only [ha]
  have hRpos : 0 < R := by norm_num [R]
  have hRlt : R < 1 := by norm_num [R]
  have hx (s : ℝ) : -1 < s ^ 2 / ε :=
    lt_of_lt_of_le (by norm_num) (div_nonneg (sq_nonneg s) hε.le)
  have hD : 0 < D := integral_eulerKernel_pos a b (R ^ 2 / ε) (-a) ha hb (hx R)
  have hcoeff : 1 + 2 * (-a) = α := by dsimp only [α]; ring
  have hgderiv (s : ℝ) (hs : 0 < s) :
      HasDerivAt g
        ((Y (s ^ 2 / ε) + 2 * (s ^ 2 / ε) * deriv Y (s ^ 2 / ε) -
          α * Y (s ^ 2 / ε)) * Real.rpow s (-α)) s := by
    have hf : HasDerivAt (fun u : ℝ => u * Y (u ^ 2 / ε))
        (Y (s ^ 2 / ε) + 2 * (s ^ 2 / ε) * deriv Y (s ^ 2 / ε)) s :=
      hasDerivAt_radial_eulerKernel a b (-a) ε s ha hb (neg_nonpos.mpr ha.le) hε
    have hp : HasDerivAt (fun u : ℝ => Real.rpow u (-α))
        ((-α) * Real.rpow s (-α - 1)) s := by
      simpa only [Real.rpow_eq_pow] using
        (Real.hasDerivAt_rpow_const (Or.inl hs.ne') :
          HasDerivAt (fun u : ℝ => u ^ (-α)) ((-α) * s ^ (-α - 1)) s)
    have hshift : Real.rpow s (-α) = Real.rpow s (-α - 1) * s := by
      simpa only [Real.rpow_eq_pow, sub_add_cancel] using
        Real.rpow_add_one hs.ne' (-α - 1)
    change HasDerivAt
      (fun u : ℝ => (u * Y (u ^ 2 / ε)) * Real.rpow u (-α)) _ s
    apply (hf.mul hp).congr_deriv
    change
      (Y (s ^ 2 / ε) + 2 * (s ^ 2 / ε) * deriv Y (s ^ 2 / ε)) *
          Real.rpow s (-α) +
        (s * Y (s ^ 2 / ε)) * ((-α) * Real.rpow s (-α - 1)) =
      (Y (s ^ 2 / ε) + 2 * (s ^ 2 / ε) * deriv Y (s ^ 2 / ε) -
        α * Y (s ^ 2 / ε)) * Real.rpow s (-α)
    rw [hshift]
    ring
  have hgderiv_pos (s : ℝ) (hs : 0 < s) :
      0 < (Y (s ^ 2 / ε) + 2 * (s ^ 2 / ε) * deriv Y (s ^ 2 / ε) -
        α * Y (s ^ 2 / ε)) * Real.rpow s (-α) := by
    have hsign := mul_integral_eulerKernel_lt_add_two_mul_deriv
      a b (-a) (s ^ 2 / ε) ha hb (neg_lt_zero.mpr ha) (hx s)
    change (1 + 2 * (-a)) * Y (s ^ 2 / ε) <
      Y (s ^ 2 / ε) + 2 * (s ^ 2 / ε) * deriv Y (s ^ 2 / ε) at hsign
    rw [hcoeff] at hsign
    exact mul_pos (sub_pos.mpr hsign) (Real.rpow_pos_of_pos hs (-α))
  have hgmono : StrictMonoOn g (Ioi (0 : ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    · intro s hs
      exact (hgderiv s hs).continuousAt.continuousWithinAt
    · intro s hs
      have hspos : 0 < s := interior_subset hs
      rw [(hgderiv s hspos).deriv]
      exact hgderiv_pos s hspos
  have hRpow : R * Real.rpow R (-α) = Real.rpow R (1 - α) := by
    simpa only [Real.rpow_eq_pow, Real.rpow_one, sub_eq_add_neg] using
      (Real.rpow_add hRpos (1 : ℝ) (-α)).symm
  have hRpowlt : Real.rpow R (1 - α) < 1 := by
    simpa only [Real.rpow_eq_pow] using
      Real.rpow_lt_one hRpos.le hRlt (sub_pos.mpr hα.2)
  have hgendpoint : g R < D := by
    change (R * D) * Real.rpow R (-α) < D
    calc
      (R * D) * Real.rpow R (-α) = D * (R * Real.rpow R (-α)) := by ring
      _ = D * Real.rpow R (1 - α) := by rw [hRpow]
      _ < D * 1 := mul_lt_mul_of_pos_left hRpowlt hD
      _ = D := mul_one D
  have hgr : g r < D := (hgmono hr.1 hRpos hr.2).trans hgendpoint
  have hcancel : Real.rpow r (-α) * Real.rpow r α = 1 := by
    calc
      Real.rpow r (-α) * Real.rpow r α = Real.rpow r (-α + α) := by
        simpa only [Real.rpow_eq_pow] using (Real.rpow_add hr.1 (-α) α).symm
      _ = 1 := by simp only [neg_add_cancel, Real.rpow_eq_pow, Real.rpow_zero]
  apply (div_lt_iff₀ hD).2
  calc
    r * Y (r ^ 2 / ε) = g r * Real.rpow r α := by
      dsimp only [g]
      rw [mul_assoc, hcancel, mul_one]
    _ < D * Real.rpow r α := mul_lt_mul_of_pos_right hgr (Real.rpow_pos_of_pos hr.1 α)
    _ = Real.rpow r α * D := mul_comm _ _

end PaperFormalization.Internal
