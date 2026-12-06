module

public import PaperFormalization.Internal.GraphAreaFaces
public import PaperFormalization.Internal.GraphAreaTransfer
public import PaperFormalization.Frozen.Section4C2Graph

/-!
# The face measures and integrals used by Lemma 4.1

These statements preserve the frozen `Fin (n - 1)` coordinates and the literal
face measure in the local Robin relation. The graph/frontier intersection is
identified exactly, then the C¹ area formula supplies precisely the square-root
factor in the frozen dimensional-reduction statement.
-/

set_option autoImplicit false

public section

open MeasureTheory MeasureTheory.Measure Set Filter Metric TopologicalSpace
open scoped NNReal ENNReal Topology ContDiff Function
open PaperFormalization.Section3
namespace PaperFormalization.Internal
-- The measure in the frozen local Robin relation, on its literal source faces.
theorem section4_faceMeasure_eq_map {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R c₁ c₂ : ℝ) (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (hW : W = section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    (i : Fin 2) :
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (section3Graph a Q ε R (fun i => (h i).val) i ∩ frontier W) =
      Measure.map (graphAreaParam a Q (if i = 0 then ε / 2 else -ε / 2) (h i).val)
        ((volume.restrict (Metric.ball 0 R)).withDensity
          (fun t => ENNReal.ofReal (graphAreaJacobian (h i).val t))) := by
  rw [hW, section3Graph_inter_frontier_gap_eq_image a Q ε R c₁ c₂ hε hc₁ _ hgeom]
  exact (map_withDensity_graphAreaJacobian a Q _ Metric.isOpen_ball (hgeom.1 i).2.2).symm

theorem integral_section4_faceMeasure {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R c₁ c₂ : ℝ) (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (hW : W = section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    (i : Fin 2) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ x, f x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict
        (section3Graph a Q ε R (fun i => (h i).val) i ∩ frontier W)) =
      ∫ t in Metric.ball 0 R,
        f (a + Q.symm (WithLp.toLp 2
          (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t))) *
        Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2) := by
  rw [hW, section3Graph_inter_frontier_gap_eq_image a Q ε R c₁ c₂ hε hc₁ _ hgeom]
  exact integral_graphAreaParam_image a Q _ Metric.isOpen_ball (hgeom.1 i).2.2 f

end PaperFormalization.Internal
