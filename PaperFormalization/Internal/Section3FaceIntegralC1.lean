module

public import PaperFormalization.Internal.GraphAreaFaces
public import PaperFormalization.Internal.GraphAreaTransfer
public import PaperFormalization.Internal.Section3FaceIntegralC1Statement

/-!
# C¹ face measures and integrals (Section 3 port of the Lemma 4.1 face integrals)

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
theorem section3C1_faceMeasure_eq_map {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R c₁ c₂ : ℝ) (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h)
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (hW : W = section3GapSet Set.univ a Q ε R h 0 R)
    (i : Fin 2) :
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (section3Graph a Q ε R h i ∩ frontier W) =
      Measure.map (graphAreaParam a Q (if i = 0 then ε / 2 else -ε / 2) (h i))
        ((volume.restrict (Metric.ball 0 R)).withDensity
          (fun t => ENNReal.ofReal (graphAreaJacobian (h i) t))) := by
  rw [hW, section3Graph_inter_frontier_gap_eq_image a Q ε R c₁ c₂ hε hc₁ _ hgeom]
  exact (map_withDensity_graphAreaJacobian a Q _ Metric.isOpen_ball (hgeom.1 i).2.2).symm

theorem integral_section3C1_faceMeasure {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R c₁ c₂ : ℝ) (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h)
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (hW : W = section3GapSet Set.univ a Q ε R h 0 R)
    (i : Fin 2) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ x, f x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict
        (section3Graph a Q ε R h i ∩ frontier W)) =
      ∫ t in Metric.ball 0 R,
        f (a + Q.symm (WithLp.toLp 2
          (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) *
        Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) := by
  rw [hW, section3Graph_inter_frontier_gap_eq_image a Q ε R c₁ c₂ hε hc₁ _ hgeom]
  exact integral_graphAreaParam_image a Q _ Metric.isOpen_ball (hgeom.1 i).2.2 f

theorem lintegral_section3C1_faceMeasure {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R c₁ c₂ : ℝ) (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h)
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (hW : W = section3GapSet Set.univ a Q ε R h 0 R)
    (i : Fin 2) (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (∫⁻ x, f x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict
        (section3Graph a Q ε R h i ∩ frontier W)) =
      ∫⁻ t in Metric.ball 0 R,
        ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) *
          f (a + Q.symm (WithLp.toLp 2
            (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) := by
  rw [hW, section3Graph_inter_frontier_gap_eq_image a Q ε R c₁ c₂ hε hc₁ _ hgeom]
  exact lintegral_graphAreaParam_image a Q _ Metric.isOpen_ball (hgeom.1 i).2.2 f

theorem section3_face_integral : section3_face_integral_statement := by
  intro n a Q ε R c₁ c₂ hε hc₁ h hgeom W hW i
  exact ⟨fun f => integral_section3C1_faceMeasure a Q ε R c₁ c₂ hε hc₁ h hgeom W hW i f,
    fun f => lintegral_section3C1_faceMeasure a Q ε R c₁ c₂ hε hc₁ h hgeom W hW i f⟩

end PaperFormalization.Internal
