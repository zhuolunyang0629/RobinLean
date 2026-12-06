module

public import PaperFormalization.Internal.GraphAreaFaceIntegrals
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! # Section 4: boundary

Tangential tests of the local Robin relation and exact normalized fibre averages.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem section4Reduced_integrable_graph {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) (c : ℝ)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IntegrableOn f (graphAreaParam a Q c φ '' U)
      (Measure.euclideanHausdorffMeasure (n - 1)) ↔
    IntegrableOn (fun t => f (graphAreaParam a Q c φ t) * graphAreaJacobian φ t) U := by
  rw [IntegrableOn, ← restrict_map_withDensity_graphAreaJacobian a Q c hU hφ,
    ((graphAreaParam_continuousOn a Q c hφ.continuousOn).measurableEmbedding hU.measurableSet
      (graphAreaParam_injective a Q c φ).injOn).integrable_map_iff]
  simp only [Set.domRestrict_eq, ← Function.comp_assoc, ENNReal.ofReal]
  rw [← (MeasurableEmbedding.subtype_coe hU.measurableSet).integrable_map_iff,
    map_comap_subtype_coe hU.measurableSet, restrict_withDensity hU.measurableSet,
    integrable_withDensity_iff_integrable_coe_smul₀
      (measurable_graphAreaJacobian φ).real_toNNReal.aemeasurable]
  simp only [Function.comp_apply, Real.coe_toNNReal _
    (zero_le_one.trans (one_le_graphAreaJacobian φ _)), smul_eq_mul, mul_comm,
    IntegrableOn]

theorem section4Reduced_test_smooth {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (fun x => ψ (Q (x - a)).fst) := by
  exact hψ.comp ((WithLp.fstL 2 ℝ _ _).contDiff.comp
    (Q.contDiff.comp (contDiff_id.sub contDiff_const)))

theorem section4Reduced_test_wall {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {R : ℝ} {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hs : tsupport ψ ⊆ Metric.ball 0 R) :
    ∀ x, ‖(Q (x - a)).fst‖ = R → ψ (Q (x - a)).fst = 0 := by
  intro x hx
  apply image_eq_zero_of_notMem_tsupport
  intro ht
  have := hs ht
  rw [Metric.mem_ball, dist_zero_right, hx] at this
  exact (lt_irrefl R) this

theorem section4Reduced_boundary_transfer {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R c₁ c₂ : ℝ) (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (hW : W = PaperFormalization.Section3.section3GapSet Set.univ a Q ε R
      (fun i => (h i).val) 0 R)
    (T : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (i : Fin 2) :
    let faceMeasure := (Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict
        (PaperFormalization.Section3.section3Graph a Q ε R (fun i => (h i).val) i ∩ frontier W)
    let tr := fun t => T (a + Q.symm (WithLp.toLp 2
      (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))
    let s := fun t => Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)
    (Integrable (fun x => (T x - g i (Q (x - a)).fst) * ψ (Q (x - a)).fst)
      faceMeasure ↔ Integrable (fun t => s t * (tr t - g i t) * ψ t)
        (volume.restrict (Metric.ball 0 R))) ∧
    (∫ x, (T x - g i (Q (x - a)).fst) * ψ (Q (x - a)).fst ∂faceMeasure) =
      ∫ t in Metric.ball 0 R, s t * (tr t - g i t) * ψ t := by
  dsimp only
  constructor
  · rw [hW, section3Graph_inter_frontier_gap_eq_image a Q ε R c₁ c₂ hε hc₁ _ hgeom]
    have ht := section4Reduced_integrable_graph a Q
      (if i = 0 then ε / 2 else -ε / 2) Metric.isOpen_ball (hgeom.1 i).2.2
      (fun x => (T x - g i (Q (x - a)).fst) * ψ (Q (x - a)).fst)
    simp only [graphAreaParam, add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply,
      WithLp.toLp_fst, graphAreaJacobian] at ht
    have heq : (fun t => Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2) *
        (T (a + Q.symm (WithLp.toLp 2
          (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t))) - g i t) * ψ t) =
        (fun t => (T (a + Q.symm (WithLp.toLp 2
          (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t))) - g i t) * ψ t *
          Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)) := by
      funext t
      ring
    rw [heq]
    exact ht
  · have ht := integral_section4_faceMeasure a Q ε R c₁ c₂ hε hc₁ h hgeom W hW i
      (fun x => (T x - g i (Q (x - a)).fst) * ψ (Q (x - a)).fst)
    simp only [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply,
      WithLp.toLp_fst] at ht
    convert ht using 1
    congr 1
    funext t
    ring

end PaperFormalization.Internal

end
