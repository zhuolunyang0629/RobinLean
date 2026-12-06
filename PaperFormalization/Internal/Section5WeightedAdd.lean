module

public import PaperFormalization.Frozen.Section5WeightedNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization.Section5
open scoped ENNReal

namespace PaperFormalization.Internal

theorem section5_weighted_add : ∀ (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (σ s : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (V : Type) [SeminormedAddCommGroup V]
    (F G : EuclideanSpace ℝ (Fin d) → V),
    AEStronglyMeasurable F (volume.restrict (S \ {0})) →
    AEStronglyMeasurable G (volume.restrict (S \ {0})) →
    section5WeightedNorm ε hε σ s S (fun t => F t + G t) ≤
      section5WeightedNorm ε hε σ s S F + section5WeightedNorm ε hε σ s S G := by
  intro d ε hε σ s S V _ F G hF hG
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (S \ {0})
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun t =>
    ‖t‖ ^ σ * (ε + ‖t‖ ^ 2) ^ (1 - s)
  let fWeight : EuclideanSpace ℝ (Fin d) → ℝ := fun t => ‖F t‖ / w t
  let gWeight : EuclideanSpace ℝ (Fin d) → ℝ := fun t => ‖G t‖ / w t
  let sumWeight : EuclideanSpace ℝ (Fin d) → ℝ := fun t => ‖F t + G t‖ / w t
  have hw : Measurable w := by
    dsimp [w]
    fun_prop
  have hfw : AEStronglyMeasurable fWeight μ := by
    dsimp [fWeight]
    exact hF.norm.div₀ hw.aestronglyMeasurable
  have hgw : AEStronglyMeasurable gWeight μ := by
    dsimp [gWeight]
    exact hG.norm.div₀ hw.aestronglyMeasurable
  have hsum : AEStronglyMeasurable (fun t => F t + G t) μ := hF.add hG
  have hsw : AEStronglyMeasurable sumWeight μ := by
    dsimp [sumWeight]
    exact hsum.norm.div₀ hw.aestronglyMeasurable
  have hpoint : ∀ t, ‖sumWeight t‖ ≤ fWeight t + gWeight t := by
    intro t
    have hden : 0 ≤ w t := by
      dsimp [w]
      positivity
    have hq : 0 ≤ ‖F t + G t‖ / w t := div_nonneg (norm_nonneg _) hden
    change |‖F t + G t‖ / w t| ≤ ‖F t‖ / w t + ‖G t‖ / w t
    rw [abs_of_nonneg hq]
    calc
      ‖F t + G t‖ / w t ≤ (‖F t‖ + ‖G t‖) / w t :=
        div_le_div_of_nonneg_right (norm_add_le _ _) hden
      _ = ‖F t‖ / w t + ‖G t‖ / w t := by rw [add_div]
  have hmono : eLpNorm sumWeight ∞ μ ≤ eLpNorm (fun t => fWeight t + gWeight t) ∞ μ :=
    eLpNorm_mono_ae_real hsw (Eventually.of_forall hpoint)
  have htri : eLpNorm (fun t => fWeight t + gWeight t) ∞ μ ≤
      eLpNorm fWeight ∞ μ + eLpNorm gWeight ∞ μ := by
    exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ ∞)
  have hresult : eLpNorm sumWeight ∞ μ ≤ eLpNorm fWeight ∞ μ + eLpNorm gWeight ∞ μ :=
    hmono.trans htri
  simpa [section5WeightedNorm, μ, w, fWeight, gWeight, sumWeight] using hresult

theorem section5_weighted_add_scalar : ∀ (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (σ s : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (F G : EuclideanSpace ℝ (Fin d) → ℝ),
    AEStronglyMeasurable F (volume.restrict (S \ {0})) →
    AEStronglyMeasurable G (volume.restrict (S \ {0})) →
    section5WeightedNorm ε hε σ s S (fun t => F t + G t) ≤
      section5WeightedNorm ε hε σ s S F + section5WeightedNorm ε hε σ s S G := by
  intro d ε hε σ s S F G hF hG
  exact section5_weighted_add d ε hε σ s S ℝ F G hF hG

end PaperFormalization.Internal

end
