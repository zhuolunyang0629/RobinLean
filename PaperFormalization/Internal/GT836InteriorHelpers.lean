module

public import PaperFormalization.Internal.GT836InteriorStatements
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.MetricSpace.HolderNorm
import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Mollify
import PaperFormalization.Internal.Section2NormComparison

/-! # GT 8.36 interior estimate: helper facts

Identity-coefficient facts for the GT 8.36 premises (quadratic form, Frobenius bound, constant
`C^α` quantities, flux against `C¹` tests), the extension of the smooth-test weak harmonic
identity to `C¹` tests (the `C¹`-test extension with `μ = 0`), and the truncation of a representative at its essential
bound. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

/-- A scalar derivative applied to `v` is the inner product of `v` with the gradient. -/
theorem gt836_fderiv_apply_eq_inner {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (t v : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ φ t) v = inner ℝ v (gradient φ t) := by
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm]

/-- The identity matrix has quadratic form `‖ξ‖²` in every dimension. -/
theorem gt836_identity_quadratic_fin {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    (Finset.sum Finset.univ (fun i : Fin n =>
      Finset.sum Finset.univ (fun j : Fin n => (if i = j then (1 : ℝ) else 0) * ξ i * ξ j))) =
      ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [pow_two]

/-- The identity matrix has squared Frobenius norm `n ≤ n²`. -/
theorem gt836_identity_frobenius_fin {n : ℕ} (hn : 1 ≤ n) :
    (Finset.sum Finset.univ (fun i : Fin n =>
      Finset.sum Finset.univ (fun j : Fin n => |(if i = j then (1 : ℝ) else 0)| ^ 2))) ≤
      (n : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum : (Finset.sum Finset.univ (fun i : Fin n =>
      Finset.sum Finset.univ (fun j : Fin n => |(if i = j then (1 : ℝ) else 0)| ^ 2))) = n := by
    simp [apply_ite (fun t : ℝ => |t| ^ 2)]
  rw [hsum]
  nlinarith

/-- Smooth-test weak harmonicity on an open set of finite volume extends to `C¹` tests
(the `C¹`-test extension with `μ = 0`, via the existing `section5_a01_gt811_weak_c1_of_smooth`). -/
theorem gt836_identity_c1_test {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hUf : volume U ≠ ⊤) {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hDu : MemLp Du 2 (volume.restrict U))
    (htest : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → (∫ x, inner ℝ (Du x) (gradient ψ x) ∂volume.restrict U) = 0)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ U) :
    (∫ x, inner ℝ (Du x) (gradient ψ x) ∂volume.restrict U) = 0 := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUf
  have hint : Integrable Du (volume.restrict U) := hDu.integrable one_le_two
  have hzero : Integrable (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) (volume.restrict U) :=
    integrable_zero _ _ _
  have key := section5_a01_gt811_weak_c1_of_smooth hU hint hzero (fun φ hφ hφc hφs => by
    simp only [zero_mul, integral_zero, add_zero, gt836_fderiv_apply_eq_inner]
    exact htest φ hφ hφc hφs) hψ hc hs
  simpa only [zero_mul, integral_zero, add_zero, gt836_fderiv_apply_eq_inner] using key

/-- The Hölder seminorm of a constant function, in lambda form. -/
theorem gt836_eHolderNorm_fun_const {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (β : ℝ≥0) (y : Y) : eHolderNorm β (fun _ : X => y) = 0 :=
  eHolderNorm_const X β y

/-- The identity-coefficient flux against a `C¹` test: `∑ᵢ Duᵢ ∂ᵢψ = ⟨Du, ∇ψ⟩`. -/
theorem gt836_identity_flux_eq {n : ℕ} (Du : EuclideanSpace ℝ (Fin n))
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hL : L = fderiv ℝ φ x) (s : ℝ) :
    (Finset.sum Finset.univ (fun i : Fin n =>
      ((Finset.sum Finset.univ (fun j : Fin n => (if i = j then (1 : ℝ) else 0) * Du j)) +
        (0 : ℝ) * s) * L (PiLp.single 2 i (1 : ℝ)))) = inner ℝ Du (gradient φ x) := by
  subst hL
  have hcoord (i : Fin n) : (fderiv ℝ φ x) (PiLp.single 2 i (1 : ℝ)) = gradient φ x i :=
    section2_gt_coordinate_eq_gradient i φ x
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_zero,
    hcoord]
  rw [PiLp.inner_apply]
  simp [mul_comm]

/-- The GT `C^α` quantity of a constant `κ` is at most `|κ|`. -/
theorem gt836_const_c0_le {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ≥0) (κ : ℝ) :
    (⨆ _x : S, ENNReal.ofReal |κ|) + eHolderNorm β (fun _ : S => κ) ≤ ENNReal.ofReal |κ| := by
  rw [gt836_eHolderNorm_fun_const, add_zero]
  exact iSup_le fun _ => le_rfl

/-- Entries of the identity matrix have absolute value at most one. -/
theorem gt836_identity_entry_abs_le {n : ℕ} (i j : Fin n) :
    |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by
  split_ifs <;> simp

/-- Truncation at the essential bound: an a.e. equal representative whose pointwise supremum on
any set is at most `‖u‖_∞`. -/
theorem gt836_truncation_rep {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hum : AEStronglyMeasurable u μ) (hM : eLpNorm u ∞ μ ≠ ⊤) (K : ℝ≥0∞) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, w =ᵐ[μ] u ∧
      K * (⨆ x : S, ENNReal.ofReal |w x|) ≤ K * eLpNorm u ∞ μ := by
  set M := (eLpNorm u ∞ μ).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨fun x => max (-M) (min (u x) M), ?_, ?_⟩
  · have hae : ∀ᵐ x ∂μ, ‖u x‖ₑ ≤ eLpNorm u ∞ μ := by
      rw [eLpNorm_exponent_top hum]
      exact ae_le_eLpNormEssSup
    filter_upwards [hae] with x hx
    have hx' : |u x| ≤ M := by
      have h := ENNReal.toReal_mono hM hx
      rwa [toReal_enorm, Real.norm_eq_abs] at h
    rw [abs_le] at hx'
    rw [min_eq_left hx'.2, max_eq_right hx'.1]
  · refine mul_le_mul_of_nonneg_left (iSup_le fun x => ?_) zero_le
    rw [← ENNReal.ofReal_toReal hM]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

end PaperFormalization.Internal

end
