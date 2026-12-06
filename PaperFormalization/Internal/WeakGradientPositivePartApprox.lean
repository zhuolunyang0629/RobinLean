module

public import PaperFormalization.Internal.WeakGradientPositivePartChain
import PaperFormalization.Internal.L2DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Positivity

/-!
# Positive parts of whole-space weak-gradient pairs

Primitives of smooth transition functions approximate the positive part.
Their derivatives vanish at zero and converge to the strict-positive indicator.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization.Sobolev
open scoped Topology

namespace PaperFormalization.Internal

/-- C¹ approximations of the positive part have bounded derivatives converging
to the strict-positive indicator, including convergence to zero at zero. -/
theorem exists_contDiff_positive_part_approximation :
    ∃ G : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ 1 (G n) ∧ G n 0 = 0 ∧ ∀ t, ‖deriv (G n) t‖ ≤ 1) ∧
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
  have hG1 (n : ℕ) : ContDiff ℝ 1 (G n) :=
    contDiff_one_iff_deriv.mpr ⟨fun t => (hGd n t).differentiableAt, by
      rw [hderiv]
      exact hSc n⟩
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

/-- The positive part of a whole-space L² weak-gradient pair has the gradient
restricted to the strict-positive set. -/
theorem has_weak_gradient_on_univ_max_zero
    {d : ℕ}
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2 volume)
    (hug : has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) u g) :
    has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (fun x => max (u x) 0) (fun x => if 0 < u x then g x else 0) := by
  classical
  obtain ⟨G, hG, hGlim, hDlim⟩ := exists_contDiff_positive_part_approximation
  have hLip (n : ℕ) : LipschitzWith 1 (G n) :=
    lipschitzWith_of_nnnorm_deriv_le (hG n).1.differentiable_one
      (fun t => by exact_mod_cast (hG n).2.2 t)
  have hDtop (n : ℕ) : MemLp (fun x => deriv (G n) (u x)) ⊤ volume :=
    memLp_top_of_bound
      ((contDiff_one_iff_deriv.mp (hG n).1).2.comp_aestronglyMeasurable
        (Lp.memLp u).aestronglyMeasurable) 1
      (Eventually.of_forall (fun x => (hG n).2.2 (u x)))
  let U x := max (u x) 0
  let V x := if 0 < u x then g x else 0
  have hU : MemLp U 2 volume := (Lp.memLp u).pos_part
  have hV : MemLp V 2 volume :=
    MemLp.indicator (nullMeasurableSet_lt aemeasurable_const
      (Lp.memLp u).aestronglyMeasurable.aemeasurable) (Lp.memLp g)
  have hGn (n : ℕ) : MemLp (fun x => G n (u x)) 2 volume :=
    (hLip n).comp_memLp (hG n).2.1 (Lp.memLp u)
  have hDn (n : ℕ) : MemLp (fun x => deriv (G n) (u x) • g x) 2 volume :=
    (hDtop n).smul (Lp.memLp g)
  have hscalar : Tendsto (fun n =>
      (eLpNorm (fun x => G n (u x) - U x) 2 volume).toReal) atTop (𝓝 0) := by
    apply tendsto_eLpNorm_toReal_zero_of_dominated
      (fun n => ((hGn n).sub hU).aestronglyMeasurable)
      ((Lp.memLp u).norm.add hU.norm)
    · intro n
      apply Eventually.of_forall
      intro x
      apply (norm_sub_le _ _).trans
      change ‖G n (u x)‖ + ‖U x‖ ≤ ‖u x‖ + ‖U x‖
      apply add_le_add _ le_rfl
      simpa only [(hG n).2.1, sub_zero, NNReal.coe_one, one_mul] using
        (hLip n).norm_sub_le (u x) 0
    · exact Eventually.of_forall (fun x => by
        simpa only [U, Pi.sub_apply, sub_self] using (hGlim (u x)).sub_const (U x))
  have hvector : Tendsto (fun n =>
      (eLpNorm (fun x => deriv (G n) (u x) • g x - V x) 2 volume).toReal)
      atTop (𝓝 0) := by
    apply tendsto_eLpNorm_toReal_zero_of_dominated
      (fun n => ((hDn n).sub hV).aestronglyMeasurable) ((Lp.memLp g).norm.const_mul 2)
    · intro n
      apply Eventually.of_forall
      intro x
      have hVnorm : ‖V x‖ ≤ ‖g x‖ := by
        dsimp only [V]
        split_ifs
        · exact le_rfl
        · simp only [norm_zero, norm_nonneg]
      calc
        ‖deriv (G n) (u x) • g x - V x‖ ≤
            ‖deriv (G n) (u x) • g x‖ + ‖V x‖ := norm_sub_le _ _
        _ ≤ ‖g x‖ + ‖g x‖ := by
          apply add_le_add _ hVnorm
          rw [norm_smul]
          exact (mul_le_mul_of_nonneg_right ((hG n).2.2 _) (norm_nonneg _)).trans_eq
            (one_mul _)
        _ = 2 * ‖g x‖ := (two_mul _).symm
    · apply Eventually.of_forall
      intro x
      have h := ((hDlim (u x)).smul_const (g x)).sub_const (V x)
      by_cases hx : 0 < u x
      · simpa only [Pi.sub_apply, V, ite_eq_left hx, one_smul, sub_self] using h
      · simpa only [Pi.sub_apply, V, ite_eq_right hx, zero_smul, sub_self] using h
  apply has_weak_gradient_on_of_tendsto_l2_pair
    (fun n => (hGn n).restrict _) (fun n => (hDn n).restrict _)
    (hU.restrict _) (hV.restrict _)
    (fun n => has_weak_gradient_on_univ_comp_contDiff u g hug
      (hG n).1 (hG n).2.1 (hG n).2.2)
  · simpa only [Pi.sub_def, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hscalar
  · simpa only [Pi.sub_def, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hvector
end PaperFormalization.Internal

end
