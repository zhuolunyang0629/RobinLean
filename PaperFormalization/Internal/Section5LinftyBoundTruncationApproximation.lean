module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! # Smooth shifted truncations with the strict-superlevel derivative limit -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
namespace PaperFormalization.Internal

/-- Smooth primitives approximate the positive part and its strict-positive derivative. -/
theorem section5_linfty_exists_smooth_positive_part_approximation :
    ∃ G : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (G n) ∧ G n 0 = 0 ∧ ∀ t, ‖deriv (G n) t‖ ≤ 1) ∧
      (∀ t, Tendsto (fun n => G n t) atTop (𝓝 (max t 0))) ∧
      (∀ t, Tendsto (fun n => deriv (G n) t) atTop (𝓝 (if 0 < t then 1 else 0))) := by
  let S : ℕ → ℝ → ℝ := fun n t => Real.smoothTransition (((n : ℝ) + 1) * t)
  let G : ℕ → ℝ → ℝ := fun n t => ∫ s in (0 : ℝ)..t, S n s
  have hSc (n : ℕ) : Continuous (S n) :=
    Real.smoothTransition.continuous.comp (continuous_const.mul continuous_id)
  have hSn (n : ℕ) (t : ℝ) : 0 ≤ S n t := Real.smoothTransition.nonneg _
  have hS1 (n : ℕ) (t : ℝ) : S n t ≤ 1 := Real.smoothTransition.le_one _
  have hSbound (n : ℕ) (t : ℝ) : ‖S n t‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hSn n t)]
    exact hS1 n t
  have hGd (n : ℕ) (t : ℝ) : HasDerivAt (G n) (S n t) t :=
    intervalIntegral.integral_hasDerivAt_right ((hSc n).intervalIntegrable _ _)
      (hSc n).aestronglyMeasurable.stronglyMeasurableAtFilter (hSc n).continuousAt
  have hderiv (n : ℕ) : deriv (G n) = S n := funext (fun t => (hGd n t).deriv)
  have hG1 (n : ℕ) : ContDiff ℝ ∞ (G n) :=
    contDiff_infty_iff_deriv.mpr ⟨fun t => (hGd n t).differentiableAt, by
      rw [hderiv]
      exact Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)⟩
  have hSzero (n : ℕ) {t : ℝ} (ht : t ≤ 0) : S n t = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht)
  have hSlim (t : ℝ) :
      Tendsto (fun n => S n t) atTop (𝓝 (if 0 < t then 1 else 0)) := by
    by_cases ht : 0 < t
    · rw [ite_eq_left ht]
      have htop : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * t) atTop atTop :=
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const ht
      have heq : (fun n => S n t) =ᶠ[atTop] fun _ => (1 : ℝ) :=
        (htop.eventually (eventually_ge_atTop 1)).mono
          (fun n hn => Real.smoothTransition.one_of_one_le hn)
      exact tendsto_const_nhds.congr' heq.symm
    · simp only [ite_eq_right ht]
      have heq : (fun n => S n t) = fun _ => (0 : ℝ) :=
        funext (fun n => hSzero n (le_of_not_gt ht))
      rw [heq]
      exact tendsto_const_nhds
  refine ⟨G, (fun n => ⟨hG1 n, by simp only [G, intervalIntegral.integral_same],
    fun t => by rw [hderiv]; exact hSbound n t⟩), ?_, ?_⟩
  · intro t
    by_cases ht : 0 < t
    · have hlim : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
          Tendsto (fun n => S n s) atTop (𝓝 (1 : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        simpa only [ite_eq_left hs.1] using hSlim s
      have hi := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioc 0 t))
        (fun _ => (1 : ℝ)) (fun n => (hSc n).aestronglyMeasurable)
        (integrable_const 1) (fun n => Eventually.of_forall (hSbound n)) hlim
      have hi' : Tendsto (fun n => G n t) atTop (𝓝 (∫ _ in (0 : ℝ)..t, (1 : ℝ))) := by
        simpa only [G, intervalIntegral.integral_of_le ht.le] using hi
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        max_eq_left ht.le] using hi' 
    · have hzero (n : ℕ) : G n t = 0 := by
        apply intervalIntegral.integral_zero_ae
        apply Eventually.of_forall
        intro s hs
        rw [Set.uIoc_of_ge (le_of_not_gt ht)] at hs
        exact hSzero n hs.2
      simpa only [hzero, max_eq_right (le_of_not_gt ht)] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · intro t
    simpa only [hderiv] using hSlim t

/-- Smooth approximations of the shifted positive part fix zero at every stage. -/
theorem section5_linfty_exists_smooth_truncation_approximation
    (k : ℝ) (hk : 0 ≤ k) :
    ∃ Φ : ℕ → ℝ → ℝ,
      (∀ j, ContDiff ℝ ∞ (Φ j) ∧ Φ j 0 = 0 ∧ ∀ r, ‖deriv (Φ j) r‖ ≤ 1) ∧
      (∀ r, Tendsto (fun j => Φ j r) atTop (𝓝 (max (r - k) 0))) ∧
      (∀ r, Tendsto (fun j => deriv (Φ j) r) atTop
        (𝓝 (if k < r then 1 else 0))) := by
  classical
  exact section5_linfty_exists_smooth_positive_part_approximation.elim fun G hG => by
    let Φ : ℕ → ℝ → ℝ := fun j r => G j (r - k) - G j (-k)
    have hd (j : ℕ) (r : ℝ) : deriv (Φ j) r = deriv (G j) (r - k) := by
      have h := ((hG.1 j).1.differentiable (by simp) (r - k)).hasDerivAt.comp r
        ((hasDerivAt_id r).sub_const k)
      simpa only [Φ, Function.comp_apply, id_eq, mul_one] using (h.sub_const (G j (-k))).deriv
    refine ⟨Φ, ?_, ?_, ?_⟩
    · intro j
      refine ⟨((hG.1 j).1.comp (contDiff_id.sub contDiff_const)).sub contDiff_const,
        by simp only [Φ, zero_sub, sub_self], ?_⟩
      intro r
      rw [hd]
      exact (hG.1 j).2.2 (r - k)
    · intro r
      have h := (hG.2.1 (r - k)).sub (hG.2.1 (-k))
      simpa only [Φ, max_eq_right (neg_nonpos.mpr hk), sub_zero] using h
    · intro r
      simpa only [hd, sub_pos] using hG.2.2 (r - k)

end PaperFormalization.Internal

end
