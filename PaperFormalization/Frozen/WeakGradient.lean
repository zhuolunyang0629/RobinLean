module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Weak gradients on Euclidean open sets

The predicate uses local integrability and the literal test-function
integration-by-parts identity with respect to Euclidean volume.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace PaperFormalization.Sobolev

/-- The locally integrable vector field `g` is the weak gradient of the
locally integrable real function `f` on the open set `Ω`. -/
def has_weak_gradient_on {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  LocallyIntegrableOn f (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
  LocallyIntegrableOn g (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
  ∀ (v : EuclideanSpace ℝ (Fin d)) (φ : TestFunction Ω ℝ ⊤),
    (∫ x, φ x * inner ℝ v (g x) ∂volume) =
      -(∫ x, (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤) x * f x
          ∂volume)

end PaperFormalization.Sobolev

end
