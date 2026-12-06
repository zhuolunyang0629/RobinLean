module

public import PaperFormalization.Frozen.Section5WeightedNorm

/-! # Restriction monotonicity for the Section 5 weighted norm -/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

/-- Restricting the weighted essential supremum to a smaller set cannot increase it. -/
theorem section5_weighted_restrict
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) (σ s : ℝ)
    (S T : Set (EuclideanSpace ℝ (Fin d)))
    (V : Type) [SeminormedAddCommGroup V]
    (F : EuclideanSpace ℝ (Fin d) → V)
    (hST : S ⊆ T) :
    PaperFormalization.Section5.section5WeightedNorm ε hε σ s S F ≤
      PaperFormalization.Section5.section5WeightedNorm ε hε σ s T F := by
  unfold PaperFormalization.Section5.section5WeightedNorm
  apply MeasureTheory.eLpNorm_mono_measure
  exact MeasureTheory.Measure.restrict_mono_set volume (by
    intro t ht
    exact ⟨hST ht.1, ht.2⟩)

end PaperFormalization.Internal
