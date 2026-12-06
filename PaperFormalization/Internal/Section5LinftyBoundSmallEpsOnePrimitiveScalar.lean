module

public import PaperFormalization.Internal.Section5HomogeneousRepLowDimPrimitive
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One-dimensional I01: OnePrimitiveScalar -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization
namespace PaperFormalization.Internal
local notation "E" => EuclideanSpace ℝ (Fin 1)

theorem section5_linfty_i01_one_primitive_bound_nonneg
    (ε σ s M : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (hs : s ≤ 1)
    (hM : 0 ≤ M) (g : ℝ → ℝ)
    (hg : ∀ᵐ t ∂volume, ‖g t‖ ≤
      M * |t| ^ (σ - 1) * (ε + t ^ 2) ^ (1 - s))
    (x : ℝ) (hx : 0 ≤ x) :
    ‖∫ t in (0 : ℝ)..x, g t‖ ≤
      M / σ * x ^ σ * (ε + x ^ 2) ^ (1 - s) := by
  let K := M * (ε + x ^ 2) ^ (1 - s)
  have hK : 0 ≤ K := mul_nonneg hM (Real.rpow_nonneg (by positivity) _)
  have hb : ∀ᵐ t ∂volume, t ∈ Set.Ioc 0 x → ‖g t‖ ≤ K * t ^ (σ - 1) := by
    filter_upwards [hg] with t ht htx
    have ht0 : 0 ≤ t := htx.1.le
    have hpow : (ε + t ^ 2) ^ (1 - s) ≤ (ε + x ^ 2) ^ (1 - s) :=
      Real.rpow_le_rpow (by positivity)
        (add_le_add le_rfl (pow_le_pow_left₀ ht0 htx.2 2)) (sub_nonneg.mpr hs)
    calc
      ‖g t‖ ≤ M * t ^ (σ - 1) * (ε + t ^ 2) ^ (1 - s) := by
        simpa only [abs_of_nonneg ht0] using ht
      _ ≤ M * t ^ (σ - 1) * (ε + x ^ 2) ^ (1 - s) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hM (Real.rpow_nonneg ht0 _))
      _ = _ := by dsimp only [K]; ring
  have hi : IntervalIntegrable (fun t : ℝ => K * t ^ (σ - 1)) volume 0 x :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith only [hσ])).const_mul K
  have hh := intervalIntegral.norm_integral_le_of_norm_le hx hb hi
  have heval : (∫ t in (0 : ℝ)..x, t ^ (σ - 1)) = x ^ σ / σ := by
    rw [integral_rpow (Or.inl (by linarith only [hσ]))]
    rw [show σ - 1 + 1 = σ by ring, Real.zero_rpow hσ.ne', sub_zero]
  rw [intervalIntegral.integral_const_mul, heval] at hh
  convert hh using 1 <;> dsimp only [K] <;> ring

/-- The same bound on both sides of the origin. -/
theorem section5_linfty_i01_one_primitive_bound
    (ε σ s M : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (hs : s ≤ 1)
    (hM : 0 ≤ M) (g : ℝ → ℝ)
    (hg : ∀ᵐ t ∂volume, ‖g t‖ ≤
      M * |t| ^ (σ - 1) * (ε + t ^ 2) ^ (1 - s))
    (x : ℝ) :
    ‖∫ t in (0 : ℝ)..x, g t‖ ≤
      M / σ * |x| ^ σ * (ε + x ^ 2) ^ (1 - s) := by
  by_cases hx : 0 ≤ x
  · simpa only [abs_of_nonneg hx] using
      section5_linfty_i01_one_primitive_bound_nonneg ε σ s M hε hσ hs hM g hg x hx
  · have hgn : ∀ᵐ t ∂volume, ‖g (-t)‖ ≤
        M * |t| ^ (σ - 1) * (ε + t ^ 2) ^ (1 - s) := by
      have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hg
      simpa only [abs_neg, neg_sq] using hn
    have hh := section5_linfty_i01_one_primitive_bound_nonneg ε σ s M hε hσ hs hM
      (fun t => g (-t)) hgn (-x) (neg_nonneg.mpr (le_of_not_ge hx))
    rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero,
      intervalIntegral.integral_symm, norm_neg] at hh
    simpa only [abs_of_neg (lt_of_not_ge hx), neg_sq] using hh

end PaperFormalization.Internal

end
