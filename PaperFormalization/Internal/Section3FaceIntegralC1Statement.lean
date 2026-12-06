module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Internal.Section4FlatteningTransport
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- Face-integral statement. Face integrals of the frozen local Robin form as graph-parameter integrals with the
area factor `√(1 + ‖Dh_i‖²)` (C¹ graphs). -/
@[expose] def section3_face_integral_statement : Prop :=
  ∀ (n : ℕ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R c₁ c₂ : ℝ), 0 < ε → 0 < c₁ →
  ∀ (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    section3_graph_geometry R c₁ c₂ h →
  ∀ (W : Set (EuclideanSpace ℝ (Fin n))),
    W = section3GapSet Set.univ a Q ε R h 0 R →
  ∀ (i : Fin 2),
    (∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      (∫ x, f x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (section3Graph a Q ε R h i ∩ frontier W)) =
        ∫ t in Metric.ball 0 R,
          f (a + Q.symm (WithLp.toLp 2
            (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) *
          Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) ∧
    (∀ f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      (∫⁻ x, f x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (section3Graph a Q ε R h i ∩ frontier W)) =
        ∫⁻ t in Metric.ball 0 R,
          ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) *
            f (a + Q.symm (WithLp.toLp 2
              (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))))

/-- For a.e. tangential point, any continuous fibre representative of the flattened H¹
function with the vertical FTC takes the chosen boundary trace values at both ends (C¹ graphs). -/
@[expose] def section3_trace_fibre_endpoints_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (ε R c₁ c₂ : ℝ), 0 < ε → 0 < R → 0 < c₁ → 0 < c₂ →
  ∀ (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    section3_graph_geometry R c₁ c₂ h →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R →
  ∀ (u : ↥(Sobolev.h1_subspace W)),
    let X := section4FlatteningMap ε (h 0) (h 1) a Q
    let V : EuclideanSpace ℝ (Fin n) → ℝ := fun y => u.val.fst (X y)
    let DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y =>
      (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (u.val.snd (X y))
    let v := fun (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) =>
      V (Q.symm (WithLp.toLp 2 (t, z)))
    let dv := fun (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) =>
      (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd
    let tr := fun (i : Fin 2) (t : EuclideanSpace ℝ (Fin (n - 1))) =>
      Section2.boundary_trace n hn W hb hl u
        (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)))
    ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R),
      ∀ w : ℝ → ℝ,
        w =ᵐ[volume.restrict (Set.Ioo (-ε) ε)] v t →
        ContinuousOn w (Set.Icc (-ε) ε) →
        (∀ z₁ ∈ Set.Icc (-ε) ε, ∀ z₂ ∈ Set.Icc (-ε) ε,
          w z₂ - w z₁ = ∫ z in z₁..z₂, dv t z) →
        w ε = tr 0 t ∧ w (-ε) = tr 1 t

end PaperFormalization.Internal
