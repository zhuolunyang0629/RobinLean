module

public import PaperFormalization.Internal.GraphAreaTransfer
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# V04a: the exact normalized graph area formula `A23.GraphArea.candidate`

For a C¹ height function `b` on an open set `W ⊆ ℝ^d` and a compact `S ⊆ W`, the graph
`y ↦ (y, b y)` in `WithLp 2 (ℝ^d × ℝ)` carries the `d`-dimensional Euclidean Hausdorff measure
`√(1 + ‖Db‖²) dy`. The open-set area formula of `GraphAreaTransfer` (with base point `0`,
identity frame and zero height offset) is restricted to `S` by indicators and injectivity of
the graph map; integrability comes from continuity on the compact sets `S` and `graph '' S`,
the latter having finite Hausdorff measure by the same formula.
-/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace PaperFormalization.Internal

/-- With base point `0`, the identity frame and zero offset, the graph parametrization is the
plain graph map `y ↦ (y, b y)`. -/
theorem gt836_graphAreaParam_refl_eq {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → ℝ) :
    graphAreaParam (0 : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (LinearIsometryEquiv.refl ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))) 0 b =
      fun y => WithLp.toLp 2 (y, b y) := by
  funext y
  simp only [graphAreaParam, zero_add]
  rfl

/-- V04a: the exact normalized graph area formula, including integrability on both sides. -/
theorem gt836_graph_area :
    ∀ d : ℕ,
    let E := EuclideanSpace ℝ (Fin d)
    let P := WithLp 2 (E × ℝ)
    ∀ (W : TopologicalSpace.Opens E) (b : E → ℝ),
    ContDiffOn ℝ 1 b (W : Set E) →
    ∀ S : Set E, IsCompact S → S ⊆ (W : Set E) →
    let graph : E → P := fun y => WithLp.toLp 2 (y, b y)
    ∀ F : P → ℝ, ContinuousOn F (graph '' S) →
    IntegrableOn F (graph '' S) (Measure.euclideanHausdorffMeasure d : Measure P) ∧
    IntegrableOn (fun y => F (graph y) * Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2)) S volume ∧
    (∫ x, F x ∂(Measure.euclideanHausdorffMeasure d : Measure P).restrict (graph '' S)) =
      ∫ y, F (graph y) * Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2) ∂volume.restrict S := by
  intro d E P W b hb S hS hSW graph F hF
  have hW : IsOpen (W : Set E) := W.isOpen
  have hgraph : graphAreaParam (0 : P) (LinearIsometryEquiv.refl ℝ P) 0 b = graph :=
    gt836_graphAreaParam_refl_eq b
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have hgc : ContinuousOn graph (W : Set E) := by
    rw [← hgraph]
    exact graphAreaParam_continuousOn _ _ _ hb.continuousOn
  have hinj : Function.Injective graph := by
    rw [← hgraph]
    exact graphAreaParam_injective _ _ _ _
  have hK : IsCompact (graph '' S) := hS.image_of_continuousOn (hgc.mono hSW)
  have hKm : MeasurableSet (graph '' S) := hK.isClosed.measurableSet
  have hJ : ContinuousOn (fun y => Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2)) (W : Set E) :=
    (continuousOn_const.add
      ((hb.continuousOn_fderiv_of_isOpen hW le_rfl).norm.pow 2)).sqrt
  have hJint : IntegrableOn (fun y => Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2)) S volume :=
    (hJ.mono hSW).integrableOn_compact hS
  -- The graph of the compact set has finite area, by the area formula with integrand one.
  have hmeas : (Measure.euclideanHausdorffMeasure d : Measure P) (graph '' S) ≠ ⊤ := by
    have h := euclideanHausdorffMeasure_graphAreaParam_image (0 : P)
      (LinearIsometryEquiv.refl ℝ P) 0 hW hb hSm hSW
    rw [hgraph] at h
    rw [h]
    exact hJint.lintegral_lt_top.ne
  refine ⟨hF.integrableOn_of_subset_isCompact hK hKm subset_rfl hmeas,
    ((hF.comp (hgc.mono hSW) (Set.mapsTo_image _ _)).mul (hJ.mono hSW)).integrableOn_compact hS,
    ?_⟩
  -- Apply the open-set formula on `W` to the indicator of `graph '' S`.
  have key := integral_graphAreaParam_image (0 : P) (LinearIsometryEquiv.refl ℝ P) 0 hW hb
    ((graph '' S).indicator F)
  rw [hgraph, setIntegral_indicator hKm,
    Set.inter_eq_right.mpr (Set.image_mono hSW)] at key
  rw [key]
  have hind : ∀ t, (graph '' S).indicator F (graph t) * graphAreaJacobian b t =
      S.indicator (fun y => F (graph y) * Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2)) t := by
    intro t
    rw [Set.indicator_image hinj, Set.indicator_mul_left]
    rfl
  simp_rw [hind]
  rw [setIntegral_indicator hSm, Set.inter_eq_right.mpr hSW]

end PaperFormalization.Internal
