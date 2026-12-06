module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Statement: graph area formula in coordinate-`j` form (proof-free)
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace PaperFormalization.Internal

/-- Graph area formula in coordinate-`j` form, with the flat measure `𝓗^{n-1}` on the plane
`{y_j = 0}` (derived from `gt836_graph_area` through the isometry of the frame normalisation). -/
def gt836_graph_area_coord_statement : Prop :=
  ∀ (n : ℕ) (j : Fin n),
  let E := EuclideanSpace ℝ (Fin n)
  let e : E := PiLp.single 2 j (1 : ℝ)
  let P : E → E := fun x => WithLp.toLp 2 (fun i => if i = j then 0 else x i)
  ∀ (O : TopologicalSpace.Opens E) (b : E → ℝ),
  ContDiffOn ℝ 1 b (O : Set E) → (∀ x ∈ (O : Set E), P x ∈ (O : Set E) ∧ b (P x) = b x) →
  ∀ S : Set E, IsCompact S → S ⊆ (O : Set E) → (∀ y ∈ S, y j = 0) →
  ∀ F : E → ℝ, ContinuousOn F ((fun y => y + b y • e) '' S) →
  IntegrableOn F ((fun y => y + b y • e) '' S) (Measure.euclideanHausdorffMeasure (n - 1) : Measure E) ∧
  (∫ x, F x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure E).restrict
      ((fun y => y + b y • e) '' S)) =
    ∫ y, F (y + b y • e) * Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2)
      ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure E).restrict S

end PaperFormalization.Internal
