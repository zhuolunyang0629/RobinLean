module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5SphereProbability
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperFormalization.Internal.Section5UHReflection
public import PaperFormalization.Internal.Section5ReducedDecayOfInputsSphere
public import PaperFormalization.Internal.Section5UHThinSymmetricSphere
public import PaperFormalization.Internal.Section5ReducedLinear
public import PaperFormalization.Internal.Section5ReducedLinearAux
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Theorem 1.1, critical case: sphere and reduced-solution helpers

* an odd `b = v₁ + v₂` has `‖b‖_{S_ρ} ≤ ‖v₁ − ⨍v₁‖_{S_ρ} + ‖v₂ − ⨍v₂‖_{S_ρ}` (the sphere mean of `b`
  vanishes, the means of `v₁, v₂` need not);
* an `L^∞` bound of an `L²` class transfers to a continuous representative on a ball;
* `vb − v₂` solves the reduced problem with `(F, G₁)` when `vb` solves with `(F, G₁ + G₂)` and `v₂`
  with `(0, G₂)` (`section5_reduced_linear`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section5

/-- Odd splitting on a sphere: the mean of `b` vanishes. -/
theorem section5_crit_odd_split {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (b v₁ v₂ : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d)
    (h1 : ContinuousOn v₁ (ball 0 R)) (h2 : ContinuousOn v₂ (ball 0 R))
    (hb : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R, b t = v₁ t + v₂ t)
    (hodd : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R, b (section5ReflE j t) = -b t) :
    eLpNorm (fun t => b t - 0) 2 (section5SphereProbability d hd ρ hρ) ≤
      eLpNorm (fun t => v₁ t - average (section5SphereProbability d hd ρ hρ) v₁) 2
          (section5SphereProbability d hd ρ hρ) +
        eLpNorm (fun t => v₂ t - average (section5SphereProbability d hd ρ hρ) v₂) 2
          (section5SphereProbability d hd ρ hρ) := by
  have := section5_sphere_isProbability d hd ρ hρ
  have hm1 := section5_sphere_memLp_of_continuousOn d hd hρ hρR v₁ h1
  have hm2 := section5_sphere_memLp_of_continuousOn d hd hρ hρR v₂ h2
  have hae : ∀ᵐ t ∂(section5SphereProbability d hd ρ hρ), b t = (v₁ + v₂) t :=
    (section5_sphere_ae_mem_ball d hd hρ hρR).mono fun t ht => hb t ht
  have hb0 := section5_ts_sphere_avg_zero hd hρ hρR b j hodd
  have havg : average (section5SphereProbability d hd ρ hρ) b =
      average (section5SphereProbability d hd ρ hρ) v₁ +
        average (section5SphereProbability d hd ρ hρ) v₂ := by
    have e1 := average_congr hae
    have e2 := average_add (hm1.integrable one_le_two) (hm2.integrable one_le_two)
    exact e1.trans e2
  have hsum : average (section5SphereProbability d hd ρ hρ) v₁ +
      average (section5SphereProbability d hd ρ hρ) v₂ = 0 := by rw [← havg, hb0]
  have hae2 : (fun t => b t - 0) =ᵐ[section5SphereProbability d hd ρ hρ]
      (fun t => (v₁ t - average (section5SphereProbability d hd ρ hρ) v₁) +
        (v₂ t - average (section5SphereProbability d hd ρ hρ) v₂)) := by
    filter_upwards [hae] with t ht
    rw [ht, Pi.add_apply]
    linear_combination hsum
  rw [eLpNorm_congr_ae hae2]
  exact eLpNorm_add_le (f := fun t => v₁ t - average (section5SphereProbability d hd ρ hρ) v₁)
    (g := fun t => v₂ t - average (section5SphereProbability d hd ρ hρ) v₂) one_le_two

/-- An `L^∞` bound of `u` on a ball holds pointwise for a continuous `v =ᵐ u` on the ball. -/
theorem section5_crit_abs_le_of_ae {d : ℕ} {R L : ℝ} (hL : 0 ≤ L)
    (v u : EuclideanSpace ℝ (Fin d) → ℝ) (hvc : ContinuousOn v (ball 0 R))
    (hvu : v =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) R)] u)
    (hu : eLpNorm u ∞ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) R)) ≤
      ENNReal.ofReal L) :
    ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R, |v t| ≤ L := by
  have hua : ∀ᵐ t ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) R)), |u t| ≤ L := by
    filter_upwards [ae_le_eLpNormEssSup (f := u)] with t ht
    have h2 := ht.trans (eLpNormEssSup_le_eLpNorm_top.trans hu)
    rw [Real.enorm_eq_ofReal_abs] at h2
    exact (ENNReal.ofReal_le_ofReal_iff hL).1 h2
  have hφ : Continuous (fun y : ℝ => max (-L) (min y L)) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hwc : ContinuousOn (fun t => max (-L) (min (v t) L)) (ball 0 R) :=
    hφ.comp_continuousOn hvc
  have hae : (fun t => max (-L) (min (v t) L)) =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) R)]
      v := by
    filter_upwards [hvu, hua] with t h1 h2
    rw [← h1] at h2
    have h3 := abs_le.1 h2
    rw [min_eq_left h3.2, max_eq_right h3.1]
  intro t ht
  have heq := Measure.eqOn_open_of_ae_eq hae isOpen_ball hwc hvc ht
  rw [← heq, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- The difference of two reduced solutions (`μ = 1`): `(F, G₁ + G₂)` minus `(0, G₂)`. -/
theorem section5_crit_diff_solution {d : ℕ} (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ) (u v : ↥(Sobolev.h1_subspace B))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (G₁ G₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u F (fun t => G₁ t + G₂ t))
    (hv : section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ v (fun _ => 0) G₂) :
    section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ ((1 : ℝ) • u + (-1 : ℝ) • v) F G₁ := by
  have h := section5_reduced_linear d B ε 1 γ hε zero_lt_one hγ u v F (fun _ => 0)
    (fun t => G₁ t + G₂ t) G₂ 1 (-1) hu hv
  have e1 : (fun t => (1 : ℝ) • F t + (-1 : ℝ) • (0 : EuclideanSpace ℝ (Fin d))) = F := by
    funext t; simp
  have e2 : (fun t => (1 : ℝ) * (G₁ t + G₂ t) + (-1 : ℝ) * G₂ t) = G₁ := by
    funext t; ring
  rw [← e1, ← e2]
  exact h

end PaperFormalization.Internal

end
