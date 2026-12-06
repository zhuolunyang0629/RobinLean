module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Geometry.Euclidean.Volume.Measure
import PaperFormalization.Internal.GraphParametrization
import PaperFormalization.Internal.HausdorffLipschitz

/-!
# Normalized Hausdorff measure of Euclidean graph images

The Lipschitz bound for a graph in orthonormal coordinates bounds its
normalized Hausdorff measure by tangential volume. Bounded parameter sets
therefore have graph images of finite measure.
-/

set_option autoImplicit false

public section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

/-- The normalized `d`-dimensional measure of a Lipschitz graph image is
bounded by tangential Euclidean volume times the `d`th power of the explicit
graph Lipschitz constant. No measurability of the parameter set is required. -/
theorem euclideanHausdorffMeasure_graph_image_le_volume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (d : ℕ) (x : E) (Q : E ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hφ : LipschitzOnWith K φ s) :
    (euclideanHausdorffMeasure d : Measure E)
        ((fun y ↦ x + Q.symm (WithLp.toLp 2 (y, φ y))) '' s) ≤
      (((2 : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal * max 1 K : ℝ≥0) : ℝ≥0∞) ^ d *
        volume s := by
  simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
    euclideanHausdorffMeasure_image_le_of_lipschitzOnWith d
      (lipschitzOnWith_graph_parametrization x Q hφ)

/-- A Lipschitz graph over a bounded Euclidean parameter set has finite
normalized Hausdorff measure in the tangential dimension. -/
theorem euclideanHausdorffMeasure_graph_image_lt_top_of_isBounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (d : ℕ) (x : E) (Q : E ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hφ : LipschitzOnWith K φ s)
    (hs : Bornology.IsBounded s) :
    (euclideanHausdorffMeasure d : Measure E)
      ((fun y ↦ x + Q.symm (WithLp.toLp 2 (y, φ y))) '' s) < ⊤ := by
  exact (euclideanHausdorffMeasure_graph_image_le_volume d x Q hφ).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hs.measure_lt_top)

end PaperFormalization.Internal

end
