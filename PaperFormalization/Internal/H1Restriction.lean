module

public import PaperFormalization.Frozen.H1Membership
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Restriction of weak gradients and H¹ membership

Restricting to a smaller open domain preserves the same ambient function
and weak gradient. Test functions on the smaller domain are included in
the larger test space without changing their ambient values or derivatives.
-/

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

/-- A weak gradient on an open set remains a weak gradient on a smaller
open set, with both ambient representatives unchanged. -/
theorem has_weak_gradient_on_mono
    {d : ℕ} {U Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : has_weak_gradient_on Ω f g) (hUΩ : U ≤ Ω) :
    has_weak_gradient_on U f g := by
  refine ⟨h.1.mono_set hUΩ, h.2.1.mono_set hUΩ, ?_⟩
  intro v φ
  let φΩ : TestFunction Ω ℝ ⊤ := TestFunction.monoCLM ℝ φ
  have hcoe : (φΩ : EuclideanSpace ℝ (Fin d) → ℝ) =
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    change ((TestFunction.monoCLM ℝ φ : TestFunction Ω ℝ ⊤) :
      EuclideanSpace ℝ (Fin d) → ℝ) = _
    rw [TestFunction.monoCLM_apply, ite_eq_left ⟨le_rfl, hUΩ⟩]
  have hderiv (x : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ v φΩ : TestFunction Ω ℝ ⊤) x =
        (TestFunction.lineDerivCLM ℝ v φ : TestFunction U ℝ ⊤) x := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φΩ le_top,
      TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ le_top, hcoe]
  simpa only [hcoe, hderiv] using h.2.2 v φΩ

end PaperFormalization.Internal

end
