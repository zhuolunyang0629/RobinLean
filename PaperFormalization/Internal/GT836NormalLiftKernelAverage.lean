module

public import PaperFormalization.Internal.GT836NormalLiftScaleKernel
import Mathlib.Tactic.FunProp

/-! # Fixed-kernel averages of Hölder data: Hölder and sup bounds -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff Convolution

namespace PaperFormalization.Internal

/-- Fixed-kernel average of scalar data against a vector-valued kernel. -/
@[expose] noncomputable def gt836_kernelAverage {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ψ : EuclideanSpace ℝ (Fin d) → V) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) : V :=
  ∫ u, h (y - s • u) • ψ u

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem gt836_kernelAverage_integrable
    {ψ : EuclideanSpace ℝ (Fin d) → V} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Continuous h)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u => h (y - s • u) • ψ u) := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) => h (y - s • u) • ψ u) :=
    (hh.comp (by fun_prop)).smul hψ
  exact hcont.integrable_of_hasCompactSupport hψc.smul_left

theorem gt836_kernelAverage_zero [CompleteSpace V]
    (ψ : EuclideanSpace ℝ (Fin d) → V) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    gt836_kernelAverage ψ h 0 y = h y • ∫ u, ψ u := by
  simp only [gt836_kernelAverage, zero_smul, sub_zero, integral_smul]

theorem gt836_kernelAverage_holder_bound
    {ψ : EuclideanSpace ℝ (Fin d) → V} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψs : ∀ u, ψ u ≠ 0 → ‖u‖ ≤ 1)
    {β K : ℝ≥0} (hβ : 0 < β) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : HolderWith K β h)
    (s s' : ℝ) (y y' : EuclideanSpace ℝ (Fin d)) :
    ‖gt836_kernelAverage ψ h s y - gt836_kernelAverage ψ h s' y'‖ ≤
      K * (‖y - y'‖ + |s - s'|) ^ (β : ℝ) * ∫ u, ‖ψ u‖ := by
  have hhc := hh.continuous hβ
  have hi := gt836_kernelAverage_integrable hψ hψc hhc s y
  have hi' := gt836_kernelAverage_integrable hψ hψc hhc s' y'
  have hψi : Integrable (fun u => ‖ψ u‖) :=
    hψ.norm.integrable_of_hasCompactSupport hψc.norm
  calc
    ‖gt836_kernelAverage ψ h s y - gt836_kernelAverage ψ h s' y'‖ =
        ‖∫ u, (h (y - s • u) - h (y' - s' • u)) • ψ u‖ := by
      rw [gt836_kernelAverage, gt836_kernelAverage, ← integral_sub hi hi']
      simp only [sub_smul]
    _ ≤ ∫ u, ((K : ℝ) * (‖y - y'‖ + |s - s'|) ^ (β : ℝ)) * ‖ψ u‖ := by
      refine norm_integral_le_of_norm_le (hψi.const_mul _) (Filter.Eventually.of_forall ?_)
      intro u
      by_cases hu : ψ u = 0
      · rw [hu, smul_zero, norm_zero, mul_zero]
      have hu1 := hψs u hu
      have hdist : ‖(y - s • u) - (y' - s' • u)‖ ≤ ‖y - y'‖ + |s - s'| := by
        calc
          ‖(y - s • u) - (y' - s' • u)‖ = ‖(y - y') - (s - s') • u‖ := by
            congr 1
            rw [sub_smul]
            abel
          _ ≤ ‖y - y'‖ + ‖(s - s') • u‖ := norm_sub_le _ _
          _ = ‖y - y'‖ + |s - s'| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖y - y'‖ + |s - s'| := by
            exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hu1
              (abs_nonneg (s - s'))).trans_eq (mul_one _))
      have hhold : |h (y - s • u) - h (y' - s' • u)| ≤
          K * (‖y - y'‖ + |s - s'|) ^ (β : ℝ) := by
        calc
          |h (y - s • u) - h (y' - s' • u)| ≤
              K * ‖(y - s • u) - (y' - s' • u)‖ ^ (β : ℝ) := by
            simpa only [dist_eq_norm, Real.norm_eq_abs] using
              hh.dist_le (y - s • u) (y' - s' • u)
          _ ≤ K * (‖y - y'‖ + |s - s'|) ^ (β : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) hdist β.coe_nonneg) K.coe_nonneg
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hhold (norm_nonneg _)
    _ = K * (‖y - y'‖ + |s - s'|) ^ (β : ℝ) * ∫ u, ‖ψ u‖ := integral_const_mul _ _

theorem gt836_kernelAverage_norm_le
    {ψ : EuclideanSpace ℝ (Fin d) → V} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hB : ∀ y, |h y| ≤ B)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖gt836_kernelAverage ψ h s y‖ ≤ B * ∫ u, ‖ψ u‖ := by
  have hψi : Integrable (fun u => ‖ψ u‖) :=
    hψ.norm.integrable_of_hasCompactSupport hψc.norm
  calc
    ‖gt836_kernelAverage ψ h s y‖ ≤ ∫ u, B * ‖ψ u‖ := by
      refine norm_integral_le_of_norm_le (hψi.const_mul _) (Filter.Eventually.of_forall ?_)
      intro u
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    _ = B * ∫ u, ‖ψ u‖ := integral_const_mul _ _

/-- The kernel derivative vanishes outside the closed unit ball. -/
theorem gt836_fderiv_kernel_support
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1)
    (u : EuclideanSpace ℝ (Fin d)) (hu : fderiv ℝ ρ u ≠ 0) : ‖u‖ ≤ 1 := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  apply hu
  have hev : ρ =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with v hv
    show ρ v = 0
    by_contra hv0
    exact (not_le.mpr hv) (hs v hv0)
  rw [hev.fderiv_eq]
  simp

/-- The scale-kernel generator vanishes outside the closed unit ball. -/
theorem gt836_scaleKernelGenerator_support
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1)
    (u : EuclideanSpace ℝ (Fin d)) (hu : gt836_scaleKernelGenerator ρ u ≠ 0) : ‖u‖ ≤ 1 := by
  by_contra hlt
  apply hu
  have h0 : ρ u = 0 := by
    by_contra h0
    exact hlt (hs u h0)
  have h1 : fderiv ℝ ρ u = 0 := by
    by_contra h1
    exact hlt (gt836_fderiv_kernel_support hs u h1)
  simp [gt836_scaleKernelGenerator, h0, h1]

end PaperFormalization.Internal

end
