module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import PaperFormalization.Internal.GraphMeasure
import PaperFormalization.Internal.GraphParametrization

/-!
# Measure and nonnegative integral bounds on graph images

For measurable parameter sets, normalized Hausdorff measure restricted to a
Lipschitz graph image is dominated by the scaled pushforward of tangential
volume. This yields a comparison for nonnegative integrals on the graph.
-/

set_option autoImplicit false

public section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

/-- Normalized Hausdorff measure restricted to a graph image is bounded by
the pushforward of restricted tangential volume, scaled by the graph
Lipschitz constant to the tangential dimension. -/
theorem euclideanHausdorffMeasure_restrict_graph_image_le_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (d : ℕ) (x : E) (Q : E ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hφ : LipschitzOnWith K φ s)
    (hs : MeasurableSet s) :
    let g : EuclideanSpace ℝ (Fin d) → E :=
      fun y ↦ x + Q.symm (WithLp.toLp 2 (y, φ y))
    let L : ℝ≥0 := (2 : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal * max 1 K
    (euclideanHausdorffMeasure d : Measure E).restrict (g '' s) ≤
      (L : ℝ≥0∞) ^ d • Measure.map g (volume.restrict s) := by
  let g : EuclideanSpace ℝ (Fin d) → E :=
    fun y ↦ x + Q.symm (WithLp.toLp 2 (y, φ y))
  let L : ℝ≥0 := (2 : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal * max 1 K
  change (euclideanHausdorffMeasure d : Measure E).restrict (g '' s) ≤
    (L : ℝ≥0∞) ^ d • Measure.map g (volume.restrict s)
  have hg : AEMeasurable g (volume.restrict s) :=
    (lipschitzOnWith_graph_parametrization x Q hφ).continuousOn.aemeasurable hs
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.restrict_apply hA, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply_of_aemeasurable hg hA, Measure.restrict_apply' hs]
  rw [← Set.image_preimage_inter g s A]
  exact euclideanHausdorffMeasure_graph_image_le_volume d x Q
    (hφ.mono Set.inter_subset_right)

end PaperFormalization.Internal

end
