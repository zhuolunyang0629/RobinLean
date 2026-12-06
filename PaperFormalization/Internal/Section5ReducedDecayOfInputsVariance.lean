module

public import PaperFormalization.Frozen.Section5SphereProbability
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Function.L2Space
import PaperFormalization.Internal.Section5SphereVariance
import PaperFormalization.Internal.Section5SphereMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Combination of centred decay and mean decay through the sphere variance identity (helper for the sphere recurrences).
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Metric
open scoped ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section5
/-- For a real `L²` function, the square of the real `L²` norm is the integral of the square. -/
theorem section5_eLpNorm_toReal_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → ℝ) (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ).toReal ^ 2 = ∫ t, |g t| ^ 2 ∂μ := by
  rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have h0 : 0 ≤ ∫ t, ‖g t‖ ^ (2 : ℝ≥0∞).toReal ∂μ :=
    integral_nonneg fun t => by positivity
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _)]
  have h2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, Real.rpow_inv_natCast_pow (by rw [← h2]; exact h0) (by norm_num)]
  congr 1
  funext t
  rw [Real.rpow_natCast, Real.norm_eq_abs]

/-- Combination of centred decay, mean decay and the sphere variance identity: the `L²` deviation
from any constant decays with the larger of the two factors. -/
theorem section5_pointed_decay_of_variance (d : ℕ) (hd : 1 ≤ d) {ρ R : ℝ} (hρ : 0 < ρ)
    (hR : 0 < R) (f : EuclideanSpace ℝ (Fin d) → ℝ) (c t l : ℝ)
    (hfρ : MemLp f 2 (section5SphereProbability d hd ρ hρ))
    (hfR : MemLp f 2 (section5SphereProbability d hd R hR))
    (ht0 : 0 ≤ t) (htl : t ≤ l)
    (hD : eLpNorm (fun x => f x - average (section5SphereProbability d hd ρ hρ) f) 2
        (section5SphereProbability d hd ρ hρ) ≤
      ENNReal.ofReal t * eLpNorm (fun x => f x - average (section5SphereProbability d hd R hR) f) 2
        (section5SphereProbability d hd R hR))
    (hm : |average (section5SphereProbability d hd ρ hρ) f - c| ≤
      l * |average (section5SphereProbability d hd R hR) f - c|) :
    eLpNorm (fun x => f x - c) 2 (section5SphereProbability d hd ρ hρ) ≤
      ENNReal.ofReal l * eLpNorm (fun x => f x - c) 2 (section5SphereProbability d hd R hR) := by
  set μρ := section5SphereProbability d hd ρ hρ with hμρ
  set μR := section5SphereProbability d hd R hR with hμR
  have : IsProbabilityMeasure μρ := ⟨(section5_sphere_mass d hd ρ hρ).2.2⟩
  have : IsProbabilityMeasure μR := ⟨(section5_sphere_mass d hd R hR).2.2⟩
  have hl0 : 0 ≤ l := ht0.trans htl
  have hcρ : MemLp (fun x => f x - c) 2 μρ := hfρ.sub (memLp_const c)
  have hcR : MemLp (fun x => f x - c) 2 μR := hfR.sub (memLp_const c)
  have haρ : MemLp (fun x => f x - average μρ f) 2 μρ := hfρ.sub (memLp_const _)
  have haR : MemLp (fun x => f x - average μR f) 2 μR := hfR.sub (memLp_const _)
  have vρ := section5_sphere_variance d hd ρ hρ f c hfρ
  have vR := section5_sphere_variance d hd R hR f c hfR
  rw [← hμρ] at vρ
  rw [← hμR] at vR
  rw [← section5_eLpNorm_toReal_sq μρ _ hcρ, ← section5_eLpNorm_toReal_sq μρ _ haρ] at vρ
  rw [← section5_eLpNorm_toReal_sq μR _ hcR, ← section5_eLpNorm_toReal_sq μR _ haR] at vR
  set Xρ := (eLpNorm (fun x => f x - c) 2 μρ).toReal
  set XR := (eLpNorm (fun x => f x - c) 2 μR).toReal
  set Dρ := (eLpNorm (fun x => f x - average μρ f) 2 μρ).toReal
  set DR := (eLpNorm (fun x => f x - average μR f) 2 μR).toReal
  have hDr : Dρ ≤ t * DR := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top haR.eLpNorm_ne_top) hD
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0] at this
  have hDρ0 : 0 ≤ Dρ := ENNReal.toReal_nonneg
  have hDR0 : 0 ≤ DR := ENNReal.toReal_nonneg
  have hXR0 : 0 ≤ XR := ENNReal.toReal_nonneg
  have hXρ0 : 0 ≤ Xρ := ENNReal.toReal_nonneg
  have hsq : Xρ ^ 2 ≤ (l * XR) ^ 2 := by
    rw [vρ, mul_pow, vR]
    have h1 : Dρ ^ 2 ≤ l ^ 2 * DR ^ 2 := by
      calc Dρ ^ 2 ≤ (t * DR) ^ 2 := pow_le_pow_left₀ hDρ0 hDr 2
        _ ≤ (l * DR) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg ht0 hDR0) (mul_le_mul_of_nonneg_right htl hDR0) 2
        _ = l ^ 2 * DR ^ 2 := by ring
    have h2 : |average μρ f - c| ^ 2 ≤ l ^ 2 * |average μR f - c| ^ 2 := by
      calc |average μρ f - c| ^ 2 ≤ (l * |average μR f - c|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hm 2
        _ = _ := by ring
    rw [mul_add]
    linarith
  have hX : Xρ ≤ l * XR := (pow_le_pow_iff_left₀ hXρ0 (mul_nonneg hl0 hXR0) (by norm_num)).1 hsq
  rw [← ENNReal.ofReal_toReal hcρ.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hcR.eLpNorm_ne_top,
    ← ENNReal.ofReal_mul hl0]
  exact ENNReal.ofReal_le_ofReal hX

end PaperFormalization.Internal

end
