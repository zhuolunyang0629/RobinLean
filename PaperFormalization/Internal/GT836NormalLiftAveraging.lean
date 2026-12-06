module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-! # Fixed-kernel variable-scale Hölder averaging -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal


/-- Averaging with a fixed kernel; the scale may be zero or signed. -/
@[expose] noncomputable def gt836_mollify {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (h : EuclideanSpace ℝ (Fin d) → F)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : F :=
  ∫ z, ρ z • h (x - t • z)

/-- A normalized smooth unit-ball kernel exists also in dimension zero. -/
theorem gt836_exists_kernel (d : ℕ) :
    ∃ ρ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ z, 0 ≤ ρ z) ∧
      (∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1) ∧ (∫ z, ρ z) = 1 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed,
    b.nonneg_normed, ?_, b.integral_normed⟩
  intro z hz
  have hmem : z ∈ Function.support (b.normed volume) := hz
  rw [b.support_normed_eq] at hmem
  exact (by simpa only [Metric.mem_ball, dist_zero_right] using hmem : ‖z‖ < 1).le

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

omit [CompleteSpace F] in
/-- Compact-kernel averages of continuous data are genuine Bochner integrals. -/
theorem gt836_integrable_kernel_smul
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : Continuous f) : Integrable (fun z => ρ z • f z) := by
  exact (hρ.smul hf).integrable_of_hasCompactSupport hc.smul_right

omit [CompleteSpace F] in
/-- A nonnegative unit-mass kernel preserves pointwise norm bounds. -/
theorem gt836_norm_average_le
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) (hn : ∀ z, 0 ≤ ρ z) (hm : (∫ z, ρ z) = 1)
    {f : EuclideanSpace ℝ (Fin d) → F} {A : ℝ}
    (hf : ∀ z, ρ z ≠ 0 → ‖f z‖ ≤ A) :
    ‖∫ z, ρ z • f z‖ ≤ A := by
  have hi : Integrable ρ := hρ.integrable_of_hasCompactSupport hc
  calc
    ‖∫ z, ρ z • f z‖ ≤ ∫ z, ρ z * A := by
      apply norm_integral_le_of_norm_le (hi.mul_const A)
      exact Filter.Eventually.of_forall fun z => by
        by_cases hz : ρ z = 0
        · simp only [hz, zero_smul, norm_zero, zero_mul, le_refl]
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hn z)]
          exact mul_le_mul_of_nonneg_left (hf z hz) (hn z)
    _ = A := by rw [integral_mul_const, hm, one_mul]

/-- At scale zero the normalized average is exactly the original datum. -/
theorem gt836_mollify_zero_scale
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hm : (∫ z, ρ z) = 1)
    (h : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    gt836_mollify ρ h 0 x = h x := by
  simp only [gt836_mollify, zero_smul, sub_zero, integral_smul_const, hm, one_smul]

omit [CompleteSpace F] in
/-- Subtraction can be brought inside these integrals. -/
theorem gt836_mollify_sub
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) {h : EuclideanSpace ℝ (Fin d) → F}
    (hh : Continuous h) (t s : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gt836_mollify ρ h t x - gt836_mollify ρ h s y =
      ∫ z, ρ z • (h (x - t • z) - h (y - s • z)) := by
  have hi (u : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun z => ρ z • h (a - u • z)) :=
    gt836_integrable_kernel_smul hρ hc
      (hh.comp (by fun_prop))
  simp only [gt836_mollify, smul_sub, integral_sub (hi t x) (hi s y)]

omit [CompleteSpace F] in
/-- Joint spatial/scale Hölder control, with the original Hölder constant. -/
theorem gt836_mollify_joint_bound
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) (hn : ∀ z, 0 ≤ ρ z)
    (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1) (hm : (∫ z, ρ z) = 1)
    {β K : ℝ≥0} (hβ : 0 < β) {h : EuclideanSpace ℝ (Fin d) → F}
    (hh : HolderWith K β h) (t s : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gt836_mollify ρ h t x - gt836_mollify ρ h s y‖ ≤
      K * (‖x - y‖ + |t - s|) ^ (β : ℝ) := by
  rw [gt836_mollify_sub hρ hc (hh.continuous hβ)]
  apply gt836_norm_average_le hρ hc hn hm
  intro z hz
  have hdist : ‖(x - t • z) - (y - s • z)‖ ≤ ‖x - y‖ + |t - s| := by
    calc
      ‖(x - t • z) - (y - s • z)‖ = ‖(x - y) - (t - s) • z‖ := by
        congr 1
        rw [sub_smul]
        abel
      _ ≤ ‖x - y‖ + ‖(t - s) • z‖ := norm_sub_le _ _
      _ = ‖x - y‖ + |t - s| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x - y‖ + |t - s| := by
        exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hs z hz)
          (abs_nonneg (t - s))).trans_eq (mul_one _))
  calc
    ‖h (x - t • z) - h (y - s • z)‖ ≤
        K * ‖(x - t • z) - (y - s • z)‖ ^ (β : ℝ) := by
      simpa only [dist_eq_norm] using hh.dist_le (x - t • z) (y - s • z)
    _ ≤ K * (‖x - y‖ + |t - s|) ^ (β : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hdist β.coe_nonneg) K.coe_nonneg

omit [CompleteSpace F] in
/-- The average itself is integrable in its averaging variable. -/
theorem gt836_mollify_integrable
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) {h : EuclideanSpace ℝ (Fin d) → F}
    (hh : Continuous h) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z => ρ z • h (x - t • z)) :=
  gt836_integrable_kernel_smul hρ hc
    (hh.comp (by fun_prop))

omit [CompleteSpace F] in
/-- The value bound is independent of scale. -/
theorem gt836_mollify_norm_bound
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) (hn : ∀ z, 0 ≤ ρ z) (hm : (∫ z, ρ z) = 1)
    {h : EuclideanSpace ℝ (Fin d) → F} (hh : Continuous h) {B : ℝ}
    (hB : ∀ y, ‖h y‖ ≤ B) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z => ρ z • h (x - t • z)) ∧ ‖gt836_mollify ρ h t x‖ ≤ B := by
  exact ⟨gt836_mollify_integrable hρ hc hh t x,
    gt836_norm_average_le hρ hc hn hm (fun z _ => hB (x - t • z))⟩


end PaperFormalization.Internal

end
