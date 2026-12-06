module

public import PaperFormalization.Internal.Section3NeumannForm
public import PaperFormalization.Internal.Section3NeumannFormIdentity

/-! Section 3 Neumann form (final form): `section3_neumann_form_statement` from the face-integral and fibre-endpoint statements
(premises `hP3a`, `hP3b`, bodies copied from Appendix A) and the staged face step
`section3_neumann_form_faces_statement`. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- The Neumann form, conditional on the face-integral and fibre-endpoint statements and on the staged face step. -/
theorem section3_neumann_form_of_faces
    (hP3a :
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
                (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)))))
    (hP3b :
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
          w ε = tr 0 t ∧ w (-ε) = tr 1 t)
    (hfaces : section3_neumann_form_faces_statement) :
    section3_neumann_form_statement :=
  section3_neumann_form_of_identity hP3a hP3b (section3_neumann_form_identity_of_faces hfaces)

end PaperFormalization.Internal
