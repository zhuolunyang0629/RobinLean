module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Lieberman 1987, journal reprint, p. 97, Dini function.
The increasing condition is read as strictly increasing.
Values at negative arguments are unused.
-/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Holder

/-- A continuous strictly increasing Dini modulus on the nonnegative half-line. -/
def lieberman_dini (ζ : ℝ → ℝ) : Prop :=
  ContinuousOn ζ (Set.Ici 0) ∧ StrictMonoOn ζ (Set.Ici 0) ∧ ζ 0 = 0 ∧
  (∀ t : ℝ, 0 ≤ t → 0 ≤ ζ t) ∧
  (∀ t : ℝ, 0 < t → MeasureTheory.IntegrableOn
    (fun s => ζ s / s) (Set.Ioc 0 t) MeasureTheory.volume)

end PaperFormalization.Holder

end
