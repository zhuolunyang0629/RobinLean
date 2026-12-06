module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperFormalization.Internal.EulerWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Integrability and positive mass of an Euler kernel

The additional power factor has a positive affine base throughout the closed unit
interval, even when its parameter is negative. These conditional integration facts
do not define a source solution or justify differentiation in a parameter.
-/

public section

open MeasureTheory Set

namespace PaperFormalization.Internal

/-- An affine base with parameter greater than minus one is positive on the unit interval. -/
theorem one_add_mul_pos_of_mem_Icc
    (x t : ℝ) (hx : -1 < x) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 + x * t := by
  rcases le_total 0 x with hnonneg | hnonpos
  · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hnonneg ht.1)
  · have hbase : 0 < 1 + x := neg_lt_iff_pos_add'.mp hx
    have hmul : x ≤ x * t := by
      simpa only [mul_one] using mul_le_mul_of_nonpos_left ht.2 hnonpos
    exact lt_of_lt_of_le hbase (add_le_add (le_refl (1 : ℝ)) hmul)

/-- Multiplication by any real power of a positive affine base preserves integrability
of the Euler weight on the unit interval. -/
theorem intervalIntegrable_eulerKernel
    (a b x p : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hx : -1 < x) :
    IntervalIntegrable (fun t : ℝ =>
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) p)
      volume 0 1 := by
  have hbase : Continuous (fun t : ℝ => 1 + x * t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hfactor : ContinuousOn (fun t : ℝ => Real.rpow (1 + x * t) p) (Icc 0 1) :=
    hbase.continuousOn.rpow_const
      (fun t ht => Or.inl (one_add_mul_pos_of_mem_Icc x t hx ht).ne')
  apply (intervalIntegrable_rpow_mul_one_sub_rpow a b ha hb).mul_continuousOn
  simpa only [uIcc_of_le zero_le_one] using hfactor

/-- The Euler kernel has strictly positive mass for every real exponent of its
positive affine factor. -/
theorem integral_eulerKernel_pos
    (a b x p : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (hx : -1 < x) :
    0 < ∫ t in (0 : ℝ)..1,
      Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) p := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_eulerKernel a b x p ha hb hx) ?_ zero_lt_one
  intro t ht
  exact mul_pos
    (mul_pos (Real.rpow_pos_of_pos ht.1 (b - 1))
      (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) (a - 1)))
    (Real.rpow_pos_of_pos (one_add_mul_pos_of_mem_Icc x t hx ⟨ht.1.le, ht.2.le⟩) p)

end PaperFormalization.Internal
