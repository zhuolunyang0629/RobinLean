module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperFormalization.Internal.EulerWeight
import PaperFormalization.Internal.EulerKernel
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameter derivative of an Euler integral

The parameter derivative is justified by one integrable bound on a neighborhood.
The endpoint-singular weight is treated by its existing integrability theorem;
no continuity of that weight at the endpoints is required. These conditional
scalar facts do not define or establish a source ODE solution.
-/

public section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace PaperFormalization.Internal

/-- Differentiating the literal Euler kernel raises the first weight exponent
and lowers the affine-factor exponent, with the expected scalar factor. -/
theorem hasDerivAt_integral_eulerKernel
    (a b p x : ℝ) (ha : 0 < a) (hb : 1 ≤ b)
    (hp : p ≤ 0) (hx : -1 < x) :
    HasDerivAt
      (fun z : ℝ => ∫ t in (0 : ℝ)..1,
        Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) *
          Real.rpow (1 + z * t) p)
      (p * ∫ t in (0 : ℝ)..1,
        Real.rpow t b * Real.rpow (1 - t) (a - 1) *
          Real.rpow (1 + x * t) (p - 1)) x := by
  let l : ℝ := (x - 1) / 2
  let η : ℝ := min 1 (1 + l)
  have hl : -1 < l := by
    dsimp only [l]
    linarith only [hx]
  have hlx : l < x := by
    dsimp only [l]
    linarith only [hx]
  have hη : 0 < η := by
    dsimp only [η]
    exact lt_min zero_lt_one (by linarith only [hl])
  have hs : Ioi l ∈ 𝓝 x := Ioi_mem_nhds hlx
  have hbase (z : ℝ) (hz : z ∈ Ioi l) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      η ≤ 1 + z * t := by
    have hlow : η ≤ 1 + l * t := by
      rcases le_total 0 l with hl0 | hl0
      · exact (min_le_left 1 (1 + l)).trans
          (le_add_of_nonneg_right (mul_nonneg hl0 ht.1))
      · have hlt : l ≤ l * t := by
          simpa only [mul_one] using mul_le_mul_of_nonpos_left ht.2 hl0
        exact (min_le_right 1 (1 + l)).trans (add_le_add (le_refl (1 : ℝ)) hlt)
    exact hlow.trans (add_le_add (le_refl (1 : ℝ)) (mul_le_mul_of_nonneg_right hz.le ht.1))
  let F : ℝ → ℝ → ℝ := fun z t =>
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + z * t) p
  let F' : ℝ → ℝ → ℝ := fun z t =>
    p * (Real.rpow t b * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + z * t) (p - 1))
  let bound : ℝ → ℝ := fun t =>
    (|p| * Real.rpow η (p - 1)) * (Real.rpow t b * Real.rpow (1 - t) (a - 1))
  have hb' : 1 ≤ b + 1 := by linarith only [hb]
  have hshift : b + 1 - 1 = b := by ring
  have hp' : p - 1 ≤ 0 := by linarith only [hp]
  have hF_int (z : ℝ) (hz : -1 < z) : IntervalIntegrable (F z) volume 0 1 :=
    intervalIntegrable_eulerKernel a b z p ha hb hz
  have hF'_int : IntervalIntegrable (F' x) volume 0 1 := by
    dsimp only [F']
    simpa only [hshift] using
      (intervalIntegrable_eulerKernel a (b + 1) x (p - 1) ha hb' hx).const_mul p
  have hbound_int : IntervalIntegrable bound volume 0 1 := by
    dsimp only [bound]
    simpa only [hshift] using
      (intervalIntegrable_rpow_mul_one_sub_rpow a (b + 1) ha hb').const_mul
        (|p| * Real.rpow η (p - 1))
  have hbound (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (z : ℝ) (hz : z ∈ Ioi l) :
      ‖F' z t‖ ≤ bound t := by
    have hw : 0 ≤ Real.rpow t b * Real.rpow (1 - t) (a - 1) :=
      mul_nonneg (Real.rpow_nonneg ht.1.le b)
        (Real.rpow_nonneg (sub_nonneg.mpr ht.2) (a - 1))
    have hlow := hbase z hz t ⟨ht.1.le, ht.2⟩
    have hpow : Real.rpow (1 + z * t) (p - 1) ≤ Real.rpow η (p - 1) :=
      Real.rpow_le_rpow_of_nonpos hη hlow hp'
    have hpow0 : 0 ≤ Real.rpow (1 + z * t) (p - 1) :=
      Real.rpow_nonneg (hη.le.trans hlow) (p - 1)
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg hpow0]
    calc
      |p| * ((Real.rpow t b * Real.rpow (1 - t) (a - 1)) *
          Real.rpow (1 + z * t) (p - 1)) ≤
          |p| * ((Real.rpow t b * Real.rpow (1 - t) (a - 1)) *
            Real.rpow η (p - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hw) (abs_nonneg p)
      _ = (|p| * Real.rpow η (p - 1)) *
          (Real.rpow t b * Real.rpow (1 - t) (a - 1)) := by ring
  have hdiff (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (z : ℝ) (hz : z ∈ Ioi l) :
      HasDerivAt (fun y => F y t) (F' z t) z := by
    have hpos : 0 < 1 + z * t := hη.trans_le (hbase z hz t ⟨ht.1.le, ht.2⟩)
    have hlin : HasDerivAt (fun y : ℝ => 1 + y * t) t z :=
      (hasDerivAt_mul_const t).const_add 1
    have hpow := hlin.rpow_const (p := p) (Or.inl hpos.ne')
    have hw := hpow.const_mul (Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1))
    have ht_pow : Real.rpow t b = Real.rpow t (b - 1) * t := by
      simpa only [Real.rpow_eq_pow, sub_add_cancel] using Real.rpow_add_one ht.1.ne' (b - 1)
    apply hw.congr_deriv
    dsimp only [F']
    rw [ht_pow]
    simp only [Real.rpow_eq_pow]
    ring
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (F := F) (F' := F')
    (s := Ioi l) (bound := bound) hs
    (by
      filter_upwards [hs] with z hz
      exact (hF_int z (hl.trans hz)).aestronglyMeasurable_restrict_uIoc)
    (hF_int x hx) hF'_int.aestronglyMeasurable_restrict_uIoc
    (by
      filter_upwards with t ht z hz
      exact hbound t (by simpa only [uIoc_of_le zero_le_one] using ht) z hz)
    hbound_int
    (by
      filter_upwards with t ht z hz
      exact hdiff t (by simpa only [uIoc_of_le zero_le_one] using ht) z hz)
  simpa only [F, F', intervalIntegral.integral_const_mul] using hmain.2

end PaperFormalization.Internal
