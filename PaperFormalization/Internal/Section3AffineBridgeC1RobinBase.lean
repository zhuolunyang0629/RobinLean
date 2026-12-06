module

public import PaperFormalization.Internal.Section3AffineBridgeC1Faces
public import PaperFormalization.Internal.Section3AffineBridgeC1Gap
public import PaperFormalization.Internal.Section5AffineBridgeRobinBase
public import PaperFormalization.Internal.Section5AffineBridgeH1
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# C¹ port: ingredients for the Robin relation after subtracting an affine function
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal Interval
open PaperFormalization
open PaperFormalization.Section3

namespace PaperFormalization.Internal

section Robin

/-- Pointwise face identity: trace of `u - ℓ` against the corrected datum. -/
theorem section3AffineBridgeC1_face_ae {n : ℕ} {ε γ R c₁ c₂ : ℝ}
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (A bn : ℝ)
    (b : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin 2) (ψ tw tu : EuclideanSpace ℝ (Fin n) → ℝ)
    (htr : tw =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier W)] fun x => tu x - (A + inner ℝ (Q.symm (WithLp.toLp 2 (b, bn))) (x - a))) :
    ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (section3Graph a Q ε R h i ∩ frontier W),
      (tw x - (g i (Q (x - a)).fst - A - inner ℝ b (Q (x - a)).fst -
        bn * ((if i = 0 then ε / 2 else -ε / 2) + (h i) (Q (x - a)).fst) -
        γ * section5AffineBridgeNormal b bn h i (Q (x - a)).fst)) * ψ x =
      (tu x - g i (Q (x - a)).fst) * ψ x +
        γ * (section5AffineBridgeNormal b bn h i (Q (x - a)).fst * ψ x) := by
  have h1 := ae_restrict_of_ae_restrict_of_subset
    (Set.inter_subset_right : section3Graph a Q ε R h i ∩ frontier W ⊆
      frontier W) htr
  have h2 := ae_restrict_mem
    (μ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))))
    ((section3AffineBridgeC1_graph_measurable (ε := ε) h hgeom a Q i).inter
      (isClosed_frontier (s := W)).measurableSet)
  filter_upwards [h1, h2] with x hx1 hx2
  have hsnd : (Q (x - a)).snd =
      (if i = 0 then ε / 2 else -ε / 2) + (h i) (Q (x - a)).fst := hx2.1.2
  rw [hx1, section5AffineBridge_inner_chart Q b bn (x - a), hsnd]
  ring

/-- Value of the normal-weighted face integral. -/
theorem section3AffineBridgeC1_face_value {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (hW : W = section3GapSet Set.univ a Q ε R h 0 R)
    (b : EuclideanSpace ℝ (Fin (n - 1))) (bn : ℝ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin 2) :
    ∫ x, section5AffineBridgeNormal b bn h i (Q (x - a)).fst * ψ x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (section3Graph a Q ε R h i ∩ frontier W) =
      ∫ t in ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        (if i = 0 then bn - fderiv ℝ (h i) t b else fderiv ℝ (h i) t b - bn) *
          ψ (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i) t))) := by
  rw [section3AffineBridgeC1_integral_faceMeasure a Q ε R c₁ c₂ hε hc₁ h hgeom W hW i]
  refine setIntegral_congr_fun measurableSet_ball fun t ht => ?_
  simp only [add_sub_cancel_left, Q.apply_symm_apply, WithLp.toLp_fst]
  rw [mul_right_comm, section5AffineBridge_normal_mul_sqrt]


theorem section3AffineBridgeC1_green_faces {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (hW : W = section3GapSet Set.univ a Q ε R h 0 R)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψw : ∀ x : EuclideanSpace ℝ (Fin n), ‖(Q (x - a)).fst‖ = R → ψ x = 0)
    (b : EuclideanSpace ℝ (Fin (n - 1))) (bn : ℝ) :
    ∫ x in W, fderiv ℝ ψ x (Q.symm (WithLp.toLp 2 (b, bn))) =
      (∫ x, section5AffineBridgeNormal b bn h 0 (Q (x - a)).fst * ψ x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (section3Graph a Q ε R h 0 ∩ frontier W)) +
      ∫ x, section5AffineBridgeNormal b bn h 1 (Q (x - a)).fst * ψ x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (section3Graph a Q ε R h 1 ∩ frontier W) := by
  have hgreen := section3AffineBridgeC1_green_gap hε hR hc₁ h hgeom a Q hψ hψw b bn
  rw [← hW] at hgreen
  rw [hgreen, section3AffineBridgeC1_face_value hε hc₁ h hgeom a Q W hW b bn ψ 0,
    section3AffineBridgeC1_face_value hε hc₁ h hgeom a Q W hW b bn ψ 1]
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  simp [h10]


end Robin

end PaperFormalization.Internal
