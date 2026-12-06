module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PaperFormalization.Internal.GraphMeasureTransfer
import PaperFormalization.Internal.GraphParametrization
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Real square-integral bounds on Lipschitz graph images

Restricted normalized surface measure is bounded by a scaled pushforward of
tangential volume. A continuous real square is integrable for that pushforward
on compact parameter sets, so measure domination gives the real integral bound.
-/

set_option autoImplicit false

public section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

/-- The real square integral of a continuous function over a compact Lipschitz
graph is bounded by its tangential square integral times the explicit graph factor. -/
theorem integral_sq_graph_image_le_volume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (d : ℕ) (x : E) (Q : E ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hφ : LipschitzOnWith K φ s)
    (hs : IsCompact s) {F : E → ℝ} (hF : Continuous F) :
    let g : EuclideanSpace ℝ (Fin d) → E :=
      fun y ↦ x + Q.symm (WithLp.toLp 2 (y, φ y))
    let L : ℝ≥0 := (2 : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal * max 1 K
    (∫ z in g '' s, (F z) ^ 2 ∂(euclideanHausdorffMeasure d : Measure E)) ≤
      (L : ℝ) ^ d * (∫ y in s, (F (g y)) ^ 2 ∂volume) := by
  let g : EuclideanSpace ℝ (Fin d) → E :=
    fun y ↦ x + Q.symm (WithLp.toLp 2 (y, φ y))
  let L : ℝ≥0 := (2 : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal * max 1 K
  let H : E → ℝ := fun z ↦ (F z) ^ 2
  have hg_cont : ContinuousOn g s :=
    (lipschitzOnWith_graph_parametrization x Q hφ).continuousOn
  have hg : AEMeasurable g (volume.restrict s) := hg_cont.aemeasurable hs.measurableSet
  have hH : StronglyMeasurable H := (hF.pow 2).stronglyMeasurable
  have hsource : Integrable (fun y ↦ H (g y)) (volume.restrict s) :=
    ContinuousOn.integrableOn_compact hs ((hF.comp_continuousOn' hg_cont).pow 2)
  have himage : Integrable H (Measure.map g (volume.restrict s)) :=
    (integrable_map_measure hH.aestronglyMeasurable hg).mpr hsource
  have hscaled : Integrable H ((L : ℝ≥0∞) ^ d • Measure.map g (volume.restrict s)) :=
    himage.smul_measure (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  change (∫ z in g '' s, H z ∂(euclideanHausdorffMeasure d : Measure E)) ≤
    (L : ℝ) ^ d * (∫ y in s, H (g y) ∂volume)
  calc
    (∫ z in g '' s, H z ∂(euclideanHausdorffMeasure d : Measure E)) ≤
        ∫ z, H z ∂((L : ℝ≥0∞) ^ d • Measure.map g (volume.restrict s)) :=
      integral_mono_measure
        (euclideanHausdorffMeasure_restrict_graph_image_le_map d x Q hφ hs.measurableSet)
        (Filter.Eventually.of_forall fun z ↦ sq_nonneg (F z)) hscaled
    _ = (L : ℝ) ^ d * (∫ y in s, H (g y) ∂volume) := by
      rw [integral_smul_measure, integral_map hg hH.aestronglyMeasurable]
      simp only [ENNReal.toReal_pow, ENNReal.coe_toReal, smul_eq_mul]

end PaperFormalization.Internal

end
