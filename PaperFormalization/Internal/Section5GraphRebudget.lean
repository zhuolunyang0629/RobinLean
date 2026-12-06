module

public import PaperFormalization.Internal.NormCharacterization
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Section 5 graph norm re-budget

The C²,σ sum norm of a graph on a ball controls the C¹,¹ sum used by the frozen Section 3
graph-geometry predicate, because the Lipschitz constant of the gradient on the convex ball is
bounded by the supremum of the second derivative. -/

set_option autoImplicit false

public section

open scoped ENNReal NNReal ContDiff
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

/-- The Lipschitz seminorm of the derivative on a ball is at most the supremum of the second
derivative, when that supremum is finite. -/
theorem section5_holder_one_le_sup_second
    {d : ℕ} {R : ℝ} (h : section4C2Graph d R)
    (hfin : section3SupNorm (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
      (fderiv ℝ (fderiv ℝ h.val)) ≠ ⊤) :
    section3HolderSeminorm 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (fderiv ℝ h.val) ≤
      section3SupNorm (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
        (fderiv ℝ (fderiv ℝ h.val)) := by
  set S2 := section3SupNorm (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (fderiv ℝ (fderiv ℝ h.val)) with hS2
  have hK : 0 ≤ S2.toReal := ENNReal.toReal_nonneg
  have hS2K : S2 = ENNReal.ofReal S2.toReal := (ENNReal.ofReal_toReal hfin).symm
  have hbound : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖fderiv ℝ (fderiv ℝ h.val) z‖ ≤ S2.toReal :=
    (section3SupNorm_le_iff _ _ _ hK).mp hS2K.le
  have hdiff : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      DifferentiableAt ℝ (fderiv ℝ h.val) z := by
    intro z hz
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ h.val) (Metric.ball 0 R) :=
      h.property.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
    exact (h1.differentiableOn (by norm_num)).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hlip : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖fderiv ℝ h.val y - fderiv ℝ h.val x‖ ≤ S2.toReal * ‖y - x‖ := fun x hx y hy =>
    Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (convex_ball _ _) hx hy
  let C : ℝ≥0 := ⟨S2.toReal, hK⟩
  have hH := (section3HolderSeminorm_le_iff_holderWith (1 : ℝ≥0)
    (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (fderiv ℝ h.val) S2.toReal hK).mpr (by
      intro x y
      simp only [NNReal.coe_one, ENNReal.rpow_one]
      have hxy := hlip y.1 y.2 x.1 x.2
      change edist (fderiv ℝ h.val x) (fderiv ℝ h.val y) ≤ (C : ℝ≥0∞) * edist x.1 y.1
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
        show (C : ℝ≥0∞) = ENNReal.ofReal S2.toReal from
          (ENNReal.ofReal_eq_coe_nnreal hK).symm, ← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal hxy)
  exact hS2K ▸ hH

/-- The C¹,¹ sum of a graph is bounded by its C²,σ norm. -/
theorem section5_c11_sum_le_c2_norm
    {d : ℕ} {R : ℝ} (σ : ℝ≥0) (h : section4C2Graph d R) (M : ℝ)
    (hN : section4C2HolderNorm σ h = ENNReal.ofReal M) :
    section3SupNorm (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) h.val +
      section3SupNorm (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (fderiv ℝ h.val) +
      section3HolderSeminorm 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
        (fderiv ℝ h.val) ≤ ENNReal.ofReal M := by
  have hfin : section3SupNorm (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
      (fderiv ℝ (fderiv ℝ h.val)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((section4C2HolderNorm_third_le σ h).trans_eq hN)
  rw [← hN, section4C2HolderNorm_eq_sum]
  exact (add_le_add le_rfl (section5_holder_one_le_sup_second h hfin)).trans le_self_add

/-- The C²,σ norm controls the C¹,¹ sum of the frozen graph-geometry predicate. -/
theorem section5_graph_norm_rebudget : ∀ (d : ℕ) (R c₁ c₂ : ℝ) (σ : ℝ≥0)
    (M : Fin 2 → ℝ) (h : Fin 2 → Section4.section4C2Graph d R),
  0 < R → (∀ i, 0 ≤ M i) →
  Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val) →
  (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  Section3.section3_graph_geometry R c₁ (1 + M 0 + M 1) (fun i => (h i).val) := by
  intro d R c₁ c₂ σ M h _ hM hgeo hnorm
  refine ⟨hgeo.1, hgeo.2.1, ?_⟩
  rw [Fin.sum_univ_two]
  calc _ ≤ ENNReal.ofReal (M 0) + ENNReal.ofReal (M 1) :=
        add_le_add (section5_c11_sum_le_c2_norm σ (h 0) (M 0) (hnorm 0))
          (section5_c11_sum_le_c2_norm σ (h 1) (M 1) (hnorm 1))
    _ = ENNReal.ofReal (M 0 + M 1) := (ENNReal.ofReal_add (hM 0) (hM 1)).symm
    _ ≤ ENNReal.ofReal (1 + M 0 + M 1) :=
        ENNReal.ofReal_le_ofReal (by rw [add_assoc]; linarith)

end PaperFormalization.Internal

end
