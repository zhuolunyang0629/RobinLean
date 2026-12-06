module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import PaperFormalization.Frozen.Section5SphereProbability
import PaperFormalization.Internal.Section5SphericalMeanPolar
public import PaperFormalization.Internal.WeakGradientCompSmooth

/-!
# Compact radial test identity

The compactly supported full-space weak identity becomes the one-dimensional
weak radial identity after signed polar integration and sphere averaging.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Polar integration converts a radial compact-test identity to its radial form. -/
theorem section5_spherical_mean_polar_radial_weak_identity
    (d : ℕ) (hd : 1 ≤ d) (R ε γ : ℝ) (hR : 0 < R)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (V η : ℝ → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hν : ν = section5SphereProbability d hd 1 zero_lt_one)
    [IsProbabilityMeasure ν]
    (ψ f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : ψ = fun x => η ‖x‖)
    (hV : ∀ r, V r = average ν (fun θ => v (r • θ)))
    (hVderiv : ∀ r ∈ Ioo (-R) R,
      deriv V r = average ν (fun θ => fderiv ℝ v (r • θ) θ))
    (hψderiv : ∀ x, x ≠ 0 → ∀ w,
      fderiv ℝ ψ x w = deriv η ‖x‖ * (inner ℝ x w / ‖x‖))
    (hF₁ : ∀ x,
      f₁ x = (ε + ‖x‖ ^ 2) * fderiv ℝ ψ x (gradient v x))
    (hF₂ : ∀ x, f₂ x = (2 / γ) * v x * ψ x)
    (hf₁cont : Continuous f₁) (hf₁c : HasCompactSupport f₁)
    (hf₁ts : tsupport f₁ ⊆ Metric.ball 0 R)
    (hf₂cont : Continuous f₂) (hf₂c : HasCompactSupport f₂)
    (hf₂ts : tsupport f₂ ⊆ Metric.ball 0 R)
    (hnorm : ∀ᵐ θ ∂ν, ‖θ‖ = 1)
    (hweak : (∫ x, f₁ x ∂volume) + (∫ x, f₂ x ∂volume) = 0) :
    (∫ r in Ioo (0 : ℝ) R,
      r ^ (d - 1) * (ε + r ^ 2) * deriv V r * deriv η r) +
      (∫ r in Ioo (0 : ℝ) R, (2 / γ) * r ^ (d - 1) * V r * η r) = 0 := by
  have hmean₁ (r : ℝ) (hr : r ∈ Ioo 0 R) :
      average ν (fun θ => f₁ (r • θ)) =
        (ε + r ^ 2) * deriv η r * deriv V r := by
    have hrSigned : r ∈ Ioo (-R) R := by
      exact ⟨lt_trans (neg_lt_zero.mpr hR) hr.1, hr.2⟩
    have hmeanAE :
        (fun θ => f₁ (r • θ)) =ᵐ[ν]
          (fun θ => ((ε + r ^ 2) * deriv η r) * fderiv ℝ v (r • θ) θ) := by
      filter_upwards [hnorm] with θ hθ
      have hnormx : ‖r • θ‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hθ, mul_one]
      have hxne : r • θ ≠ 0 := by
        intro hx
        have hz := congrArg norm hx
        rw [hnormx, norm_zero] at hz
        exact (ne_of_gt hr.1) hz
      have hψrad := hψderiv (r • θ) hxne (gradient v (r • θ))
      have hinner : inner ℝ (r • θ) (gradient v (r • θ)) =
          r * fderiv ℝ v (r • θ) θ := by
        calc
          _ = fderiv ℝ v (r • θ) (r • θ) := by
            rw [real_inner_comm, inner_gradient_left]
          _ = r * fderiv ℝ v (r • θ) θ := by
            rw [map_smul]
            simp [smul_eq_mul]
      have hψgrad : fderiv ℝ ψ (r • θ) (gradient v (r • θ)) =
          deriv η r * fderiv ℝ v (r • θ) θ := by
        rw [hψrad, hnormx, hinner]
        field_simp [ne_of_gt hr.1]
      calc
        f₁ (r • θ) = (ε + ‖r • θ‖ ^ 2) *
            fderiv ℝ ψ (r • θ) (gradient v (r • θ)) := hF₁ _
        _ = ((ε + r ^ 2) * deriv η r) * fderiv ℝ v (r • θ) θ := by
          rw [hnormx, hψgrad]
          ring
    calc
      _ = ∫ θ, f₁ (r • θ) ∂ν := by rw [average_eq_integral]
      _ = ∫ θ, ((ε + r ^ 2) * deriv η r) *
            fderiv ℝ v (r • θ) θ ∂ν := integral_congr_ae hmeanAE
      _ = ((ε + r ^ 2) * deriv η r) *
            ∫ θ, fderiv ℝ v (r • θ) θ ∂ν := by rw [integral_const_mul]
      _ = ((ε + r ^ 2) * deriv η r) *
            average ν (fun θ => fderiv ℝ v (r • θ) θ) := by
          rw [← average_eq_integral]
      _ = (ε + r ^ 2) * deriv η r * deriv V r := by
          rw [← hVderiv r hrSigned]
  have hmean₂ (r : ℝ) (hr : r ∈ Ioo 0 R) :
      average ν (fun θ => f₂ (r • θ)) = (2 / γ) * η r * V r := by
    have hmeanAE :
        (fun θ => f₂ (r • θ)) =ᵐ[ν]
          (fun θ => ((2 / γ) * η r) * v (r • θ)) := by
      filter_upwards [hnorm] with θ hθ
      have hnormx : ‖r • θ‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hθ, mul_one]
      have hψx : ψ (r • θ) = η r := by
        rw [hψ]
        change η ‖r • θ‖ = η r
        rw [hnormx]
      calc
        f₂ (r • θ) = (2 / γ) * v (r • θ) * ψ (r • θ) := hF₂ _
        _ = (2 / γ) * η r * v (r • θ) := by rw [hψx]; ring
    calc
      _ = ∫ θ, f₂ (r • θ) ∂ν := by rw [average_eq_integral]
      _ = ∫ θ, ((2 / γ) * η r) * v (r • θ) ∂ν := integral_congr_ae hmeanAE
      _ = ((2 / γ) * η r) * ∫ θ, v (r • θ) ∂ν := by rw [integral_const_mul]
      _ = ((2 / γ) * η r) * average ν (fun θ => v (r • θ)) := by
          rw [← average_eq_integral]
      _ = (2 / γ) * η r * V r := by rw [← hV r]
  let c : ℝ := ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere).real Set.univ
  have hpolar₁ := section5_compact_signed_polar d hd R hR f₁ hf₁cont hf₁c hf₁ts
  have hpolar₂ := section5_compact_signed_polar d hd R hR f₂ hf₂cont hf₂c hf₂ts
  have hfull₁ : (∫ x, f₁ x ∂volume) = c *
      (∫ r in Ioo (0 : ℝ) R,
        r ^ (d - 1) * average ν (fun θ => f₁ (r • θ)) ∂volume) := by
    simpa only [c, hν] using hpolar₁
  have hfull₂ : (∫ x, f₂ x ∂volume) = c *
      (∫ r in Ioo (0 : ℝ) R,
        r ^ (d - 1) * average ν (fun θ => f₂ (r • θ)) ∂volume) := by
    simpa only [c, hν] using hpolar₂
  have hrad₁ :
      (∫ r in Ioo (0 : ℝ) R,
        r ^ (d - 1) * average ν (fun θ => f₁ (r • θ)) ∂volume) =
      ∫ r in Ioo (0 : ℝ) R,
        r ^ (d - 1) * (ε + r ^ 2) * deriv V r * deriv η r ∂volume := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp
    rw [hmean₁ r hr]
    ring
  have hrad₂ :
      (∫ r in Ioo (0 : ℝ) R,
        r ^ (d - 1) * average ν (fun θ => f₂ (r • θ)) ∂volume) =
      ∫ r in Ioo (0 : ℝ) R,
        (2 / γ) * r ^ (d - 1) * V r * η r ∂volume := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp
    rw [hmean₂ r hr]
    ring
  have hcpos : 0 < c := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    dsimp [c]
    change 0 < ENNReal.toReal (((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) Set.univ)
    exact ENNReal.toReal_pos
      (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero volume))
      (measure_ne_top _ _)
  have hc : c ≠ 0 := ne_of_gt hcpos
  have htarget₁ :
      (∫ x, f₁ x ∂volume) = c *
        (∫ r in Ioo (0 : ℝ) R,
          r ^ (d - 1) * (ε + r ^ 2) * deriv V r * deriv η r ∂volume) := by
    rw [hfull₁, hrad₁]
  have htarget₂ :
      (∫ x, f₂ x ∂volume) = c *
        (∫ r in Ioo (0 : ℝ) R,
          (2 / γ) * r ^ (d - 1) * V r * η r ∂volume) := by
    rw [hfull₂, hrad₂]
  have hcancel : c *
      ((∫ r in Ioo (0 : ℝ) R,
          r ^ (d - 1) * (ε + r ^ 2) * deriv V r * deriv η r ∂volume) +
       (∫ r in Ioo (0 : ℝ) R,
          (2 / γ) * r ^ (d - 1) * V r * η r ∂volume)) = 0 := by
    calc
      _ = c * (∫ r in Ioo (0 : ℝ) R,
              r ^ (d - 1) * (ε + r ^ 2) * deriv V r * deriv η r ∂volume) +
            c * (∫ r in Ioo (0 : ℝ) R,
              (2 / γ) * r ^ (d - 1) * V r * η r ∂volume) := by ring
      _ = 0 := by rw [← htarget₁, ← htarget₂]; exact hweak
  exact (mul_eq_zero.mp hcancel).resolve_left hc


end PaperFormalization.Internal
