module

public import PaperFormalization.Frozen.WeakGradient
import PaperFormalization.Internal.WeakGradientBasic

/-!
# Linear operations on weak gradients

The literal weak-gradient relation is preserved by zero, addition, and
real scalar multiplication. Integral linearity uses the integrability of
the defining test products.
-/

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

variable {d : ℕ}
variable {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
variable {f f' : EuclideanSpace ℝ (Fin d) → ℝ}
variable {g g' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- The zero vector field is a weak gradient of the zero function. -/
theorem has_weak_gradient_on_zero :
    has_weak_gradient_on Ω (fun _ => 0) (fun _ => 0) := by
  refine ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, ?_⟩
  intro v φ
  simp only [inner_zero_right, mul_zero, integral_zero, neg_zero]

/-- Adding functions and their weak gradients preserves the defining identity. -/
theorem has_weak_gradient_on_add
    (h : has_weak_gradient_on Ω f g) (h' : has_weak_gradient_on Ω f' g') :
    has_weak_gradient_on Ω (fun x => f x + f' x) (fun x => g x + g' x) := by
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, ?_⟩
  intro v φ
  obtain ⟨hl, hr⟩ := integrable_test_products_of_has_weak_gradient_on h v φ
  obtain ⟨hl', hr'⟩ := integrable_test_products_of_has_weak_gradient_on h' v φ
  simp only [inner_add_right, mul_add]
  rw [integral_add hl hl', integral_add hr hr', h.2.2 v φ, h'.2.2 v φ]
  exact (neg_add _ _).symm

/-- Multiplying a function and its weak gradient by any real scalar preserves
the defining identity, including when the scalar is zero. -/
theorem has_weak_gradient_on_smul (c : ℝ)
    (h : has_weak_gradient_on Ω f g) :
    has_weak_gradient_on Ω (fun x => c * f x) (fun x => c • g x) := by
  refine ⟨?_, h.2.1.smul c, ?_⟩
  · have hcf : LocallyIntegrableOn (fun x => c • f x) Ω volume := h.1.smul c
    simpa only [smul_eq_mul] using hcf
  · intro v φ
    let ψ : TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ v φ
    obtain ⟨hl, hr⟩ := integrable_test_products_of_has_weak_gradient_on h v φ
    have hlc : (∫ x, c * (φ x * inner ℝ v (g x)) ∂volume) =
        c * ∫ x, φ x * inner ℝ v (g x) ∂volume := by
      simpa only [smul_eq_mul] using Integrable.integral_smul c hl
    have hrc : (∫ x, c * (ψ x * f x) ∂volume) =
        c * ∫ x, ψ x * f x ∂volume := by
      simpa only [smul_eq_mul] using Integrable.integral_smul c hr
    have hright : (∫ x, ψ x * (c * f x) ∂volume) =
        c * ∫ x, ψ x * f x ∂volume := by
      calc
        (∫ x, ψ x * (c * f x) ∂volume) =
            ∫ x, c * (ψ x * f x) ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun x => mul_left_comm (ψ x) c (f x))
        _ = c * ∫ x, ψ x * f x ∂volume := hrc
    calc
      (∫ x, φ x * inner ℝ v (c • g x) ∂volume) =
          ∫ x, c * (φ x * inner ℝ v (g x)) ∂volume := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro x
        change φ x * inner ℝ v (c • g x) = c * (φ x * inner ℝ v (g x))
        rw [inner_smul_right]
        exact mul_left_comm (φ x) c (inner ℝ v (g x))
      _ = c * ∫ x, φ x * inner ℝ v (g x) ∂volume := hlc
      _ = c * -(∫ x, ψ x * f x ∂volume) := congrArg (c * ·) (h.2.2 v φ)
      _ = -(c * ∫ x, ψ x * f x ∂volume) := mul_neg c _
      _ = -(∫ x, ψ x * (c * f x) ∂volume) := congrArg Neg.neg hright.symm

end PaperFormalization.Internal
