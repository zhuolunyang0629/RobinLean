module

public import PaperFormalization.Internal.Section5ReducedDilationMeasure
public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import PaperFormalization.Internal.WeakGradientComp

/-! # The dilation on `L²` classes and on weak gradients

`section5DilationLp` sends an `L²(B_R)` class `f` to the `L²(B_1)` class of `f(R ·)`; it scales
distances by a fixed constant, hence is continuous. The weak-gradient relation is transported
by the C¹ diffeomorphism theorem `has_weak_gradient_on_comp_diffeo`, whose adjoint derivative
is multiplication by `R`.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
open PaperFormalization

namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))

/-- Dilation of an `L²` class on `B_R` to an `L²` class on `B_1`. -/
noncomputable def section5DilationLp (d : ℕ) (V : Type*) [NormedAddCommGroup V] (R : ℝ)
    (hR : 0 < R) (f : Lp V 2 (volume.restrict (Metric.ball (0 : E d) R))) :
    Lp V 2 (volume.restrict (Metric.ball (0 : E d) 1)) :=
  (section5_dilation_memLp_ball d R hR (Lp.memLp f)).toLp (fun t => f (R • t))

theorem section5DilationLp_coeFn (d : ℕ) (V : Type*) [NormedAddCommGroup V] (R : ℝ)
    (hR : 0 < R) (f : Lp V 2 (volume.restrict (Metric.ball (0 : E d) R))) :
    (section5DilationLp d V R hR f : E d → V) =ᵐ[volume.restrict (Metric.ball (0 : E d) 1)]
      fun t => f (R • t) :=
  MemLp.coeFn_toLp _

theorem section5DilationLp_dist (d : ℕ) (V : Type*) [NormedAddCommGroup V] (R : ℝ)
    (hR : 0 < R) (f g : Lp V 2 (volume.restrict (Metric.ball (0 : E d) R))) :
    dist (section5DilationLp d V R hR f) (section5DilationLp d V R hR g) =
      (ENNReal.ofReal ((R ^ d)⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal * dist f g := by
  rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  congr 1
  have hae : (⇑(section5DilationLp d V R hR f - section5DilationLp d V R hR g))
      =ᵐ[volume.restrict (Metric.ball (0 : E d) 1)] fun t => (⇑(f - g)) (R • t) := by
    filter_upwards [Lp.coeFn_sub (section5DilationLp d V R hR f) (section5DilationLp d V R hR g),
      section5DilationLp_coeFn d V R hR f, section5DilationLp_coeFn d V R hR g,
      section5_dilation_ae_eq_ball d R hR (Lp.coeFn_sub f g)] with t h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
  rw [eLpNorm_congr_ae hae]
  have h := section5_dilation_eLpNorm d R hR (Metric.ball 0 R) (⇑(f - g)) 2
  rwa [section5_dilation_preimage_ball d R hR] at h

theorem section5DilationLp_continuous (d : ℕ) (V : Type*) [NormedAddCommGroup V] (R : ℝ)
    (hR : 0 < R) : Continuous (section5DilationLp d V R hR) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal
    ((ENNReal.ofReal ((R ^ d)⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal)) fun f g => ?_).continuous
  rw [section5DilationLp_dist, Real.coe_toNNReal _ ENNReal.toReal_nonneg]

theorem section5_dilation_hasFDerivAt (d : ℕ) (R : ℝ) (y : E d) :
    HasFDerivAt (fun t : E d => R • t) (R • ContinuousLinearMap.id ℝ (E d)) y :=
  (hasFDerivAt_id y).const_smul R

/-- The derivative of the dilation is self-adjoint multiplication by `R`. -/
theorem section5_dilation_adjoint_fderiv (d : ℕ) (R : ℝ) (y w : E d) :
    (ContinuousLinearMap.adjoint (fderiv ℝ (fun t : E d => R • t) y)) w = R • w := by
  rw [(section5_dilation_hasFDerivAt d R y).fderiv]
  simp [ContinuousLinearMap.adjoint_id]

theorem section5_dilation_norm_fderiv_le (d : ℕ) (R : ℝ) (hR : 0 < R) (y : E d) :
    ‖fderiv ℝ (fun t : E d => R • t) y‖ ≤ R + R⁻¹ := by
  rw [(section5_dilation_hasFDerivAt d R y).fderiv]
  refine (norm_smul_le R (ContinuousLinearMap.id ℝ (E d))).trans ?_
  rw [Real.norm_eq_abs, abs_of_pos hR]
  have h1 : ‖ContinuousLinearMap.id ℝ (E d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [inv_pos.mpr hR, norm_nonneg (ContinuousLinearMap.id ℝ (E d))]

/-- Weak gradients on `B_R` pull back to weak gradients on `B_1`: `∇(f(R ·)) = R (∇f)(R ·)`. -/
theorem section5_dilation_has_weak_gradient (d : ℕ) (R : ℝ) (hR : 0 < R)
    (f : E d → ℝ) (g : E d → E d)
    (hf : MemLp f 2 (volume.restrict (Metric.ball (0 : E d) R)))
    (hg : MemLp g 2 (volume.restrict (Metric.ball (0 : E d) R)))
    (hfg : Sobolev.has_weak_gradient_on ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ f g) :
    Sobolev.has_weak_gradient_on ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
      (fun t => f (R • t)) (fun t => R • g (R • t)) := by
  have hpre := section5_dilation_preimage_ball d R hR
  have h := has_weak_gradient_on_comp_diffeo (d := d)
    ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    (fun t => R • t) (fun t => R⁻¹ • t)
    (fun y hy => by
      change y ∈ Metric.ball (0 : E d) 1 at hy
      rw [← hpre] at hy
      exact hy)
    (fun x hx => by
      change x ∈ Metric.ball (0 : E d) R at hx
      change R⁻¹ • x ∈ Metric.ball (0 : E d) 1
      rw [← hpre]
      change R • R⁻¹ • x ∈ Metric.ball (0 : E d) R
      rwa [smul_inv_smul₀ hR.ne'])
    (fun y _ => inv_smul_smul₀ hR.ne' y) (fun x _ => smul_inv_smul₀ hR.ne' x)
    (contDiff_id.const_smul R).contDiffOn (contDiff_id.const_smul R⁻¹).contDiffOn
    (R + R⁻¹)
    (fun y _ => section5_dilation_norm_fderiv_le d R hR y)
    (fun x _ => by
      have h := section5_dilation_norm_fderiv_le d R⁻¹ (inv_pos.mpr hR) x
      rwa [inv_inv, add_comm] at h)
    f g hf hg hfg
  have h3 := h.2.2
  simp only [section5_dilation_adjoint_fderiv] at h3
  exact h3

end PaperFormalization.Internal

end
