module

public import PaperFormalization.Internal.Section3NeumannFormStatement
public import PaperFormalization.Internal.Section3NeumannFormIdentityStatement
public import PaperFormalization.Internal.Section3NeumannFormPullback
public import PaperFormalization.Internal.Section3NeumannFormCoefficients
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! Section 3 Neumann form: `section3_neumann_form_statement` from the chart facts, the coefficient bounds, the staged identity
and the two face/fibre statements (premises `hP3a`, `hP3b`, copied from Appendix A). -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- Assembly. The target `section3_neumann_form_statement` follows from the chart facts, the coefficient bounds, the
staged identity and the face-integral and fibre-endpoint statements (premises `hP3a`, `hP3b`: the bodies of
`section3_face_integral_statement` and `section3_trace_fibre_endpoints_statement`, Appendix A,
copied mechanically). -/
theorem section3_neumann_form_of_identity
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
    (hid : section3_neumann_form_identity_statement) :
    section3_neumann_form_statement := by
  intro n hn β hβ0 hβ1 γ₀ R c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨ν, K, hν, hK, hcoef⟩ :=
    section3_neumann_form_coefficients n β hβ0 hβ1 γ₀ R c₁ c₂ hγ₀ hR hc₁ hc₂
  refine ⟨ν, K, hν, hK, ?_⟩
  intro γ ε hγ hε a Q h hg W hb hl hW g u hgH hsol ξ hξ r hlegal T Ψ P w Dw D
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    hcoef γ ε hγ hε Q h hg g hgH ξ hξ hlegal
  refine ⟨section3NFCoeffA ε h Q ξ r, section3NFDrift γ h Q ξ r,
    fun z => -section3NFDrift γ h Q ξ r z, section3NFFlux γ h g Q ξ r,
    section3NFZeroth γ h Q ξ r, section3NFSource γ h g Q ξ r,
    section3_neumann_form_h1 hn hR hc₁ hc₂ hε a Q h hg W hW u ξ hξ hlegal,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
  exact hid n hn β γ R c₁ c₂ ε hβ0 (hγ₀.trans_le hγ) hR hc₁ hc₂ hε a Q h hg W hb hl hW g u hgH
    hsol (fun i => hP3a n a Q ε R c₁ c₂ hε hc₁ h hg W hW i)
    (hP3b n hn ε R c₁ c₂ hε hR hc₁ hc₂ h hg a Q W hb hl hW u) ξ hξ hlegal

end PaperFormalization.Internal
