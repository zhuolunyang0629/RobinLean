module

public import PaperFormalization.Internal.Section2InclusionBlueprintDefs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Section 8, inclusion estimate: pointwise and measurability facts for the variable flux

The variable flux is `q x = (Tp x - Tm x) / (k * γ x)` with `γ ≥ γ₀ > 0` and `γ` continuous on the
frontier of the inclusion; here: the pointwise bound `|a / (k γ)| ≤ (k γ₀)⁻¹ |a|`, almost-everywhere
measurability of `q` and the resulting `L^p` and `L^∞` bounds relative to the jump. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal

namespace PaperFormalization.Internal

theorem section8_tins_flux_pointwise {a k γ γ₀ : ℝ} (hk : 0 < k) (hγ₀ : 0 < γ₀) (hγ : γ₀ ≤ γ) :
    ‖a / (k * γ)‖ ≤ (k * γ₀)⁻¹ * ‖a‖ := by
  have hγpos : 0 < γ := lt_of_lt_of_le hγ₀ hγ
  have hkγ : 0 < k * γ := mul_pos hk hγpos
  have h1 : ‖a / (k * γ)‖ = ‖a‖ / (k * γ) := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hkγ, Real.norm_eq_abs]
  rw [h1, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (mul_pos hk hγ₀) (mul_le_mul_of_nonneg_left hγ (le_of_lt hk))) (norm_nonneg a)

theorem section8_tins_flux_aestronglyMeasurable {n : ℕ} (S : Set (section2_a32_space n))
    (hS : MeasurableSet S) (J γ : section2_a32_space n → ℝ) (k : ℝ)
    (μ : Measure (section2_a32_space n))
    (hJ : AEStronglyMeasurable J (μ.restrict S)) (hγc : ContinuousOn γ S)
    (hγ : ∀ x ∈ S, 0 < γ x) :
    AEStronglyMeasurable (fun x => J x / (k * γ x)) (μ.restrict S) := by
  have hinv : ContinuousOn (fun x => (γ x)⁻¹) S := hγc.inv₀ (fun x hx => (hγ x hx).ne')
  have hinv' : AEStronglyMeasurable (fun x => (γ x)⁻¹) (μ.restrict S) :=
    hinv.aestronglyMeasurable hS
  have h := (hJ.mul hinv').const_mul (k⁻¹)
  refine h.congr (Filter.Eventually.of_forall (fun x => ?_))
  simp only [Pi.mul_apply, div_eq_mul_inv, mul_inv]
  ring

theorem section8_tins_flux_ae_bound {n : ℕ} (S : Set (section2_a32_space n))
    (hS : MeasurableSet S) (J γ : section2_a32_space n → ℝ) (k γ₀ : ℝ)
    (μ : Measure (section2_a32_space n)) (hk : 0 < k) (hγ₀ : 0 < γ₀)
    (hγ : ∀ x ∈ S, γ₀ ≤ γ x) :
    ∀ᵐ x ∂μ.restrict S, ‖J x / (k * γ x)‖ ≤ (k * γ₀)⁻¹ * ‖J x‖ :=
  ae_restrict_of_forall_mem hS (fun x hx => section8_tins_flux_pointwise hk hγ₀ (hγ x hx))

theorem section8_tins_flux_memLp {n : ℕ} (S : Set (section2_a32_space n))
    (hS : MeasurableSet S) (J γ : section2_a32_space n → ℝ) (k γ₀ : ℝ)
    (μ : Measure (section2_a32_space n)) (hk : 0 < k) (hγ₀ : 0 < γ₀)
    (hγ : ∀ x ∈ S, γ₀ ≤ γ x) (hγc : ContinuousOn γ S) (hJ : MemLp J 2 (μ.restrict S)) :
    MemLp (fun x => J x / (k * γ x)) 2 (μ.restrict S) :=
  hJ.of_le_mul (section8_tins_flux_aestronglyMeasurable S hS J γ k μ hJ.aestronglyMeasurable hγc
    (fun x hx => lt_of_lt_of_le hγ₀ (hγ x hx)))
    (section8_tins_flux_ae_bound S hS J γ k γ₀ μ hk hγ₀ hγ)

theorem section8_tins_flux_eLpNorm_top {n : ℕ} (S : Set (section2_a32_space n))
    (hS : MeasurableSet S) (J γ : section2_a32_space n → ℝ) (k γ₀ : ℝ)
    (μ : Measure (section2_a32_space n)) (hk : 0 < k) (hγ₀ : 0 < γ₀)
    (hγ : ∀ x ∈ S, γ₀ ≤ γ x) (hγc : ContinuousOn γ S)
    (hJ : AEStronglyMeasurable J (μ.restrict S)) :
    eLpNorm (fun x => J x / (k * γ x)) ∞ (μ.restrict S) ≤
      ENNReal.ofReal ((k * γ₀)⁻¹) * eLpNorm J ∞ (μ.restrict S) :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (section8_tins_flux_aestronglyMeasurable S hS J γ k μ hJ hγc
      (fun x hx => lt_of_lt_of_le hγ₀ (hγ x hx)))
    (section8_tins_flux_ae_bound S hS J γ k γ₀ μ hk hγ₀ hγ) ∞

end PaperFormalization.Internal

end
