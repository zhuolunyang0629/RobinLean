module

public import PaperFormalization.Internal.Section5UHVerticalGreen
public import PaperFormalization.Internal.Section5UHS3Global
public import PaperFormalization.Internal.Section5GapScales
public import PaperFormalization.Internal.Section3FirstEstimateData
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Coeff
public import PaperFormalization.Internal.WeakGradientCompSmooth
public import PaperFormalization.Internal.WeakGradientBasic
public import PaperFormalization.Frozen.Section3GapSet
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Module.Connected
public import PaperFormalization.Frozen.Section3Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.Cauchy
public import PaperFormalization.Internal.Section3RobinC1Tests
public import PaperFormalization.Internal.Section5UHGapPaths
public import PaperFormalization.Internal.Section5UHHarmonicMax
public import PaperFormalization.Internal.Section3AffineGeometry
public import Mathlib.Topology.ExtendFrom
public import PaperFormalization.Internal.Section5AffineBridgeGreen
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Internal.GapDomainData
public import PaperFormalization.Internal.Section4FibreMeasure
public import PaperFormalization.Internal.Section5UHLocalTrace
public import PaperFormalization.Internal.Section3FaceIntegralC1
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PaperFormalization.Internal.Section5UHGapPathIncrement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Set
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.DefEqTransformations

/-! Section 5 (Lemma 5.5), vertical derivative bound: face values of the layer test functions in Green's identity; face points lie on
the frontier of the gap. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

theorem section5_vd_chart_point (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) :
    Q (a + Q.symm (WithLp.toLp 2 (t, z)) - a) = WithLp.toLp 2 (t, z) := by
  rw [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply]

/-- Green's identity for a face test function `φ(t) F(ς_i (z - c_i - h_i t))`: only the face `i`
contributes. -/
theorem section5_vd_green_face {ε R c₁ c₂ : ℝ} (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hgeom : section3_graph_geometry R c₁ c₂ h)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (i : Fin 2) {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {F : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφs : tsupport φ ⊆ Metric.ball 0 R) (hF : ContDiff ℝ 1 F)
    (hF0 : ∀ s ≤ -ε, F s = 0) (b : EuclideanSpace ℝ (Fin (n - 1))) (β : ℝ) :
    ∫ x in section3GapSet Set.univ a Q ε R h 0 R,
        fderiv ℝ (fun x => φ (Q (x - a)).fst * F ((if i = 0 then (1 : ℝ) else -1) *
          ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)))) x
          (Q.symm (WithLp.toLp 2 (b, β))) =
      (if i = 0 then (1 : ℝ) else -1) *
        ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
          (β - fderiv ℝ (h i) t b) * (φ t * F 0) := by
  have hH : ContDiffOn ℝ 1 (h i) (Metric.ball 0 R) := (hgeom.1 i).2.2
  have hψ := section5_vd_test_contDiff (n := n) a Q (c := if i = 0 then ε / 2 else -ε / 2)
    (ς := if i = 0 then (1 : ℝ) else -1) hH hφ hF hφs
  have hwall : ∀ x : EuclideanSpace ℝ (Fin n), ‖(Q (x - a)).fst‖ = R →
      φ (Q (x - a)).fst * F ((if i = 0 then (1 : ℝ) else -1) *
          ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst))) = 0 := by
    intro x hx
    have : (Q (x - a)).fst ∉ tsupport φ := fun h' => by
      have := hφs h'
      rw [mem_ball_zero_iff] at this
      linarith
    rw [image_eq_zero_of_notMem_tsupport this, zero_mul]
  rw [section5_vd_green_gap hε hR hc₁ h hgeom a Q hψ hwall b β]
  have hgap : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      ε ≤ (ε / 2 + h 0 t) - (-ε / 2 + h 1 t) := fun t ht =>
    section3_graph_gap_lower_bound hc₁.le hgeom ht
  have hval : ∀ (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ),
      φ (Q (a + Q.symm (WithLp.toLp 2 (t, z)) - a)).fst *
        F ((if i = 0 then (1 : ℝ) else -1) * ((Q (a + Q.symm (WithLp.toLp 2 (t, z)) - a)).snd -
          ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (a + Q.symm (WithLp.toLp 2 (t, z)) - a)).fst))) =
      φ t * F ((if i = 0 then (1 : ℝ) else -1) * (z - ((if i = 0 then ε / 2 else -ε / 2) + h i t))) := by
    intro t z
    rw [section5_vd_chart_point]
    rfl
  simp only [hval]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · simp only [eq_self_iff_true, ite_true, one_mul]
    have h2 : ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        (fderiv ℝ (h 1) t b - β) * (φ t * F (-ε / 2 + h 1 t - (ε / 2 + h 0 t))) = 0 := by
      refine (setIntegral_congr_fun measurableSet_ball fun t ht => ?_).trans (integral_zero _ _)
      show (fderiv ℝ (h 1) t b - β) * (φ t * F (-ε / 2 + h 1 t - (ε / 2 + h 0 t))) = 0
      rw [hF0 (-ε / 2 + h 1 t - (ε / 2 + h 0 t)) (by linarith [hgap t ht]), mul_zero, mul_zero]
    rw [h2, add_zero]
    refine setIntegral_congr_fun measurableSet_ball fun t _ => ?_
    show (β - fderiv ℝ (h 0) t b) * (φ t * F (ε / 2 + h 0 t - (ε / 2 + h 0 t))) =
      (β - fderiv ℝ (h 0) t b) * (φ t * F 0)
    rw [sub_self]
  · simp only [show ((1 : Fin 2) = 0) = False from by decide, ite_false]
    have h1 : ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        (β - fderiv ℝ (h 0) t b) * (φ t * F (-1 * (ε / 2 + h 0 t - (-ε / 2 + h 1 t)))) = 0 := by
      refine (setIntegral_congr_fun measurableSet_ball fun t ht => ?_).trans (integral_zero _ _)
      show (β - fderiv ℝ (h 0) t b) * (φ t * F (-1 * (ε / 2 + h 0 t - (-ε / 2 + h 1 t)))) = 0
      rw [hF0 (-1 * (ε / 2 + h 0 t - (-ε / 2 + h 1 t))) (by linarith [hgap t ht]), mul_zero, mul_zero]
    rw [h1, zero_add, neg_one_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_ball fun t _ => ?_
    show (fderiv ℝ (h 1) t b - β) * (φ t * F (-1 * (-ε / 2 + h 1 t - (-ε / 2 + h 1 t)))) =
      -((β - fderiv ℝ (h 1) t b) * (φ t * F 0))
    rw [sub_self, mul_zero]
    ring

theorem section5_vd_graph_measurableSet {ε R : ℝ} {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hh : ∀ i, ContinuousOn (h i) (Metric.ball 0 R)) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (i : Fin 2) : MeasurableSet (section3Graph a Q ε R h i) := by
  have hT : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst :=
    (WithLp.continuous_fst 2 _ _).comp (Q.continuous.comp (continuous_id.sub continuous_const))
  have hZ : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).snd :=
    (WithLp.continuous_snd 2 _ _).comp (Q.continuous.comp (continuous_id.sub continuous_const))
  set U := {x : EuclideanSpace ℝ (Fin n) | ‖(Q (x - a)).fst‖ < R}
  have hUo : IsOpen U := isOpen_lt hT.norm continuous_const
  have hf : ContinuousOn (fun x => (Q (x - a)).snd -
      ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)) U :=
    hZ.continuousOn.sub (continuousOn_const.add
      ((hh i).comp hT.continuousOn (fun x hx => mem_ball_zero_iff.mpr hx)))
  have hO := hf.isOpen_inter_preimage hUo (isOpen_compl_singleton (x := (0 : ℝ)))
  have heq : section3Graph a Q ε R h i = U \ (U ∩ (fun x => (Q (x - a)).snd -
      ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)) ⁻¹' {0}ᶜ) := by
    ext x
    simp only [section3Graph, Set.mem_setOf_eq, Set.mem_diff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_compl_iff, Set.mem_singleton_iff, not_and, not_not, U, sub_eq_zero]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ => h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 h1⟩
  rw [heq]
  exact hUo.measurableSet.diff hO.measurableSet

/-- The face points over the chart ball lie on the frontier of the gap. -/
theorem section5_vd_face_mem_frontier {ε R c₁ c₂ : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hgeom : section3_graph_geometry R c₁ c₂ h)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (i : Fin 2) {t : EuclideanSpace ℝ (Fin (n - 1))} (ht : t ∈ Metric.ball 0 R) :
    a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) ∈
      frontier (section3GapSet Set.univ a Q ε R h 0 R) := by
  have hhc : ∀ i, ContinuousOn (h i) (Metric.ball 0 R) := fun i => (hgeom.1 i).2.2.continuousOn
  have hWo := section3_gap_set_isOpen a Q ε R h hhc
  rw [hWo.frontier_eq]
  have hgap := section3_graph_gap_lower_bound (ε := ε) hc₁.le hgeom ht
  have htR : ‖t‖ < R := mem_ball_zero_iff.mp ht
  have key : ∀ z₀ ς : ℝ, (∀ s : ℝ, 0 < s → s < ε →
      -ε / 2 + h 1 t < z₀ - ς * s ∧ z₀ - ς * s < ε / 2 + h 0 t) →
      ¬ (-ε / 2 + h 1 t < z₀ ∧ z₀ < ε / 2 + h 0 t) →
      a + Q.symm (WithLp.toLp 2 (t, z₀)) ∈
        closure (section3GapSet Set.univ a Q ε R h 0 R) \ section3GapSet Set.univ a Q ε R h 0 R := by
    intro z₀ ς hin hout
    refine ⟨?_, ?_⟩
    · have hlim : Tendsto (fun s : ℝ => a + Q.symm (WithLp.toLp 2 (t, z₀ - ς * s))) (𝓝[>] 0)
          (𝓝 (a + Q.symm (WithLp.toLp 2 (t, z₀)))) := by
        have hc : Continuous fun s : ℝ => a + Q.symm (WithLp.toLp 2 (t, z₀ - ς * s)) := by
          have : Continuous fun s : ℝ => WithLp.toLp 2 (t, z₀ - ς * s) :=
            (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.continuous.comp
              (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id)))
          exact continuous_const.add (Q.symm.continuous.comp this)
        have := hc.tendsto 0
        simp only [mul_zero, sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hε)] with s hs hsε
      have hs' : 0 < s := hs
      obtain ⟨h1, h2⟩ := hin s hs' hsε
      refine ⟨trivial, ?_, ?_, ?_, ?_⟩ <;> rw [section5_vd_chart_point]
      · exact htR
      · exact h1
      · exact h2
      · simpa using htR
    · rintro ⟨-, -, h2, h3, -⟩
      rw [section5_vd_chart_point] at h2 h3
      exact hout ⟨h2, h3⟩
  fin_cases i
  · exact key (ε / 2 + h 0 t) 1 (fun s hs hsε => ⟨by linarith, by linarith⟩)
      (fun h' => by linarith [h'.2])
  · exact key (-ε / 2 + h 1 t) (-1) (fun s hs hsε => ⟨by linarith, by linarith⟩)
      (fun h' => by linarith [h'.1])

end PaperFormalization.Internal
