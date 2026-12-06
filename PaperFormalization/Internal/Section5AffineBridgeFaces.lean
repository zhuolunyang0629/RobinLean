module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Internal.GapDomainData
public import PaperFormalization.Internal.LipschitzBoundaryMeasure
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Face measures and normal weights for the affine bridge

Measurability of the face graphs and integrability of the bounded normal weights.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal Interval
open PaperFormalization
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

section Faces

/-- The outward-normal pairing of the constant vector `(b, bₙ)` with face `i`, as in the frozen
Robin datum correction. -/
noncomputable def section5AffineBridgeNormal {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) (bn : ℝ)
    (h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin 2) (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (if i = 0 then -inner ℝ b (gradient (h i) t) + bn else inner ℝ b (gradient (h i) t) - bn) /
    Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)

theorem section5AffineBridge_inner_gradient {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (t b : EuclideanSpace ℝ (Fin d)) : inner ℝ b (gradient f t) = fderiv ℝ f t b := by
  rw [real_inner_comm, inner_gradient_left]

theorem section5AffineBridge_normal_eq {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) (bn : ℝ)
    (h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin 2) (t : EuclideanSpace ℝ (Fin d)) :
    section5AffineBridgeNormal b bn h i t =
      (if i = 0 then -fderiv ℝ (h i) t b + bn else fderiv ℝ (h i) t b - bn) /
        Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) := by
  simp only [section5AffineBridgeNormal, section5AffineBridge_inner_gradient]

theorem section5AffineBridge_normal_mul_sqrt {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) (bn : ℝ)
    (h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin 2) (t : EuclideanSpace ℝ (Fin d)) :
    section5AffineBridgeNormal b bn h i t * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) =
      if i = 0 then bn - fderiv ℝ (h i) t b else fderiv ℝ (h i) t b - bn := by
  have hs : 0 < Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [section5AffineBridge_normal_eq, div_mul_cancel₀ _ hs.ne']
  split_ifs <;> ring

theorem section5AffineBridge_normal_abs_le {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) (bn : ℝ)
    (h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin 2) (t : EuclideanSpace ℝ (Fin d)) :
    |section5AffineBridgeNormal b bn h i t| ≤ ‖fderiv ℝ (h i) t‖ * ‖b‖ + |bn| := by
  have hs : 1 ≤ Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) := by
    rw [Real.one_le_sqrt]; nlinarith [sq_nonneg ‖fderiv ℝ (h i) t‖]
  have hb : |fderiv ℝ (h i) t b| ≤ ‖fderiv ℝ (h i) t‖ * ‖b‖ := by
    simpa [Real.norm_eq_abs] using (fderiv ℝ (h i) t).le_opNorm b
  rw [section5AffineBridge_normal_eq, abs_div, abs_of_pos (lt_of_lt_of_le one_pos hs)]
  refine (div_le_self (abs_nonneg _) hs).trans ?_
  split_ifs
  · exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
  · exact (abs_sub _ _).trans (by linarith)

theorem section5AffineBridge_graph_measurable {n : ℕ} {ε R c₁ c₂ : ℝ}
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (i : Fin 2) :
    MeasurableSet (section3Graph a Q ε R (fun i => (h i).val) i) := by
  obtain ⟨g, hg⟩ := section3_graph_lipschitz_extensions hgeom
  have hEq : section3Graph a Q ε R (fun i => (h i).val) i = section3Graph a Q ε R g i := by
    ext x
    simp only [section3Graph, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have hm : (Q (x - a)).fst ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by simpa using h1
      exact ⟨h1, by rw [h2]; congr 1; exact (hg i).2 hm⟩
    · rintro ⟨h1, h2⟩
      have hm : (Q (x - a)).fst ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by simpa using h1
      exact ⟨h1, by rw [h2]; congr 1; exact ((hg i).2 hm).symm⟩
  rw [hEq]
  have hfst : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst :=
    (WithLp.fstL 2 ℝ _ ℝ).continuous.comp (Q.continuous.comp (continuous_id.sub continuous_const))
  have hsnd : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).snd :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).continuous.comp
      (Q.continuous.comp (continuous_id.sub continuous_const))
  unfold section3Graph
  rw [Set.setOf_and]
  exact (measurableSet_lt hfst.norm.measurable measurable_const).inter
    (measurableSet_eq_fun hsnd.measurable
      (measurable_const.add ((hg i).1.continuous.measurable.comp hfst.measurable)))

theorem section5AffineBridge_normal_integrable {n : ℕ} {ε R c₁ c₂ : ℝ}
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : Continuous ψ)
    (b : EuclideanSpace ℝ (Fin (n - 1))) (bn : ℝ) (i : Fin 2) :
    Integrable (fun x => section5AffineBridgeNormal b bn (fun i => (h i).val) i (Q (x - a)).fst *
        ψ x)
      ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (section3Graph a Q ε R (fun i => (h i).val) i ∩
          frontier (W : Set (EuclideanSpace ℝ (Fin n))))) := by
  set H : Measure (EuclideanSpace ℝ (Fin n)) := Measure.euclideanHausdorffMeasure (n - 1) with hH
  set S := section3Graph a Q ε R (fun i => (h i).val) i ∩
    frontier (W : Set (EuclideanSpace ℝ (Fin n))) with hS
  have hSm : MeasurableSet S := (section5AffineBridge_graph_measurable h hgeom a Q i).inter
    isClosed_frontier.measurableSet
  have hfinS : H S < ⊤ := (measure_mono Set.inter_subset_right).trans_lt
    (euclideanHausdorffMeasure_frontier_lt_top_of_has_lipschitz_boundary hb hl)
  haveI : IsFiniteMeasure (H.restrict S) := isFiniteMeasure_restrict.mpr hfinS.ne
  have hcpt : IsCompact (frontier (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨Kψ, hKψ⟩ := hcpt.exists_bound_of_continuousOn hψ.continuousOn
  have m1 : Measurable fun t : EuclideanSpace ℝ (Fin (n - 1)) => fderiv ℝ (h i).val t b :=
    measurable_fderiv_apply_const ℝ _ b
  have m2 : Measurable fun t : EuclideanSpace ℝ (Fin (n - 1)) => ‖fderiv ℝ (h i).val t‖ :=
    (measurable_fderiv ℝ _).norm
  have hmeas : Measurable fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
      section5AffineBridgeNormal b bn (fun i => (h i).val) i t := by
    simp only [section5AffineBridge_normal_eq]
    have hsq : Measurable fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
        Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2) :=
      Real.continuous_sqrt.measurable.comp ((m2.pow_const 2).const_add 1)
    by_cases hi0 : i = 0
    · simp only [if_pos hi0]
      exact (m1.neg.add_const bn).div hsq
    · simp only [if_neg hi0]
      exact (m1.sub_const bn).div hsq
  have hfst : Measurable fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst :=
    ((WithLp.fstL 2 ℝ _ ℝ).continuous.comp
      (Q.continuous.comp (continuous_id.sub continuous_const))).measurable
  refine Integrable.of_bound (C := ((max c₂ 0 * ‖b‖ + |bn|) * Kψ))
    ((hmeas.comp hfst).mul hψ.measurable).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem hSm fun x hx => ?_
  obtain ⟨hxg, hxf⟩ := hx
  have ht : (Q (x - a)).fst ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
    simpa using hxg.1
  have hN := section5AffineBridge_normal_abs_le b bn (fun i => (h i).val) i (Q (x - a)).fst
  have hder := (section3_graph_sup_bounds hgeom i ht).2
  have hψx : ‖ψ x‖ ≤ Kψ := hKψ x hxf
  rw [norm_mul, Real.norm_eq_abs]
  have hN' : |section5AffineBridgeNormal b bn (fun i => (h i).val) i (Q (x - a)).fst| ≤
      max c₂ 0 * ‖b‖ + |bn| :=
    hN.trans (add_le_add (mul_le_mul_of_nonneg_right hder (norm_nonneg b)) le_rfl)
  exact mul_le_mul hN' hψx (norm_nonneg _) ((abs_nonneg _).trans hN')

end Faces

end PaperFormalization.Internal
