module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # L² identities for piecewise coordinates -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace PaperFormalization.Internal

namespace Section2PiecewiseCoordinates

theorem norm_sq_lp_eq_integral
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  calc
    ‖f‖ ^ 2 = inner ℝ f f := by rw [← real_inner_self_eq_norm_sq]
    _ = ∫ x, inner ℝ (f x) (f x) ∂μ := L2.inner_def f f
    _ = ∫ x, ‖f x‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => real_inner_self_eq_norm_sq (f x)

theorem norm_sq_lp_union_eq_set_integrals
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {A B : Set α}
    (hdisj : Disjoint A B) (hB : MeasurableSet B)
    (f : Lp E 2 (μ.restrict (A ∪ B))) :
    ‖f‖ ^ 2 =
      (∫ x in A, ‖f x‖ ^ 2 ∂μ) + (∫ x in B, ‖f x‖ ^ 2 ∂μ) := by
  rw [norm_sq_lp_eq_integral]
  have hf : IntegrableOn (fun x => ‖f x‖ ^ 2) (A ∪ B) μ := by
    exact (Lp.memLp f).norm.integrable_sq
  rw [setIntegral_union hdisj hB (hf.mono_set Set.subset_union_left)
    (hf.mono_set Set.subset_union_right)]

theorem max_weighted_bulk_bound
    (k : Fin 2 → ℝ)
    (T S₀ S₁ t₀ t₁ I : ℝ)
    (hT : 0 ≤ T) (hS₀ : 0 ≤ S₀) (hS₁ : 0 ≤ S₁)
    (ht₀ : t₀ ≤ (k 0)⁻¹ * S₀) (ht₁ : t₁ ≤ (k 1)⁻¹ * S₁)
    (hI : T + S₀ + S₁ ≤ I) :
    T + t₀ + t₁ ≤ max 1 (max (k 0)⁻¹ (k 1)⁻¹) * I := by
  let K : ℝ := max (k 0)⁻¹ (k 1)⁻¹
  let C : ℝ := max 1 K
  have hK₀ : (k 0)⁻¹ ≤ K := le_max_left _ _
  have hK₁ : (k 1)⁻¹ ≤ K := le_max_right _ _
  have hC₁ : 1 ≤ C := le_max_left _ _
  have hKC : K ≤ C := le_max_right _ _
  have hT' : T ≤ C * T := by
    calc
      T = 1 * T := by ring
      _ ≤ C * T := mul_le_mul_of_nonneg_right hC₁ hT
  have ht₀' : t₀ ≤ C * S₀ := by
    calc
      t₀ ≤ (k 0)⁻¹ * S₀ := ht₀
      _ ≤ K * S₀ := mul_le_mul_of_nonneg_right hK₀ hS₀
      _ ≤ C * S₀ := mul_le_mul_of_nonneg_right hKC hS₀
  have ht₁' : t₁ ≤ C * S₁ := by
    calc
      t₁ ≤ (k 1)⁻¹ * S₁ := ht₁
      _ ≤ K * S₁ := mul_le_mul_of_nonneg_right hK₁ hS₁
      _ ≤ C * S₁ := mul_le_mul_of_nonneg_right hKC hS₁
  have hscaled : T + t₀ + t₁ ≤ C * (T + S₀ + S₁) := by
    nlinarith [hT', ht₀', ht₁']
  have hC_nonneg : 0 ≤ C := le_trans zero_le_one hC₁
  simpa only [C, K] using
    hscaled.trans (mul_le_mul_of_nonneg_left hI hC_nonneg)

end Section2PiecewiseCoordinates

end PaperFormalization.Internal

end
