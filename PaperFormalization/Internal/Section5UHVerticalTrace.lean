module

public import PaperFormalization.Internal.Section5UHVerticalFace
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

/-! Section 5 (Lemma 5.5), vertical derivative bound: the Robin face term with the trace replaced by the continuous representative. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

/-- The local trace identification on the image of a closed tangential ball: the trace is the continuous representative. -/
theorem section5_vd_face_trace_ae (hn : 2 ≤ n) {ε R c₁ c₂ : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hgeom : section3_graph_geometry R c₁ c₂ h)
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))}
    {hl : Geometry.has_lipschitz_boundary W}
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R)
    (u : ↥(Sobolev.h1_subspace W)) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContinuousOn v (closure (W : Set (EuclideanSpace ℝ (Fin n))) ∩
      {x | ‖(Q (x - a)).fst‖ < R / 2}))
    (hvu : v =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (i : Fin 2) {t₀ : EuclideanSpace ℝ (Fin (n - 1))} {ρ : ℝ} (hρ : 0 < ρ) (hball : ‖t₀‖ + ρ < R / 2) :
    ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))),
      x ∈ (fun t => a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) ''
          Metric.closedBall t₀ ρ →
        Section2.boundary_trace n hn W hb hl u x = v x := by
  have hhc : ∀ i, ContinuousOn (h i) (Metric.ball 0 R) := fun i => (hgeom.1 i).2.2.continuousOn
  have hρR : Metric.closedBall t₀ ρ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2) := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm] at ht
    rw [mem_ball_zero_iff]
    have := norm_sub_norm_le t t₀
    linarith
  have hR2 : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2) ⊆ Metric.ball 0 R := by
    apply Metric.ball_subset_ball
    have : 0 ≤ ‖t₀‖ := norm_nonneg _
    linarith
  have hpc : ContinuousOn (fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
      a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) (Metric.ball 0 R) := by
    have : ContinuousOn (fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
        WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) (Metric.ball 0 R) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_id.prodMk (continuousOn_const.add (hhc i)))
    exact continuousOn_const.add (Q.symm.continuous.comp_continuousOn this)
  have hΓc : IsClosed ((fun t => a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) ''
      Metric.closedBall t₀ ρ) :=
    ((isCompact_closedBall t₀ ρ).image_of_continuousOn (hpc.mono (hρR.trans hR2))).isClosed
  have hΓf : (fun t => a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) ''
      Metric.closedBall t₀ ρ ⊆ frontier (W : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hW]
    exact section5_vd_face_mem_frontier hε hc₁ hgeom a Q i (hR2 (hρR ht))
  have hΓO : (fun t => a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) ''
      Metric.closedBall t₀ ρ ⊆ {x | ‖(Q (x - a)).fst‖ < R / 2} := by
    rintro _ ⟨t, ht, rfl⟩
    show ‖(Q (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) - a)).fst‖ < R / 2
    rw [section5_vd_chart_point]
    exact mem_ball_zero_iff.mp (hρR ht)
  have hT : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst :=
    (WithLp.continuous_fst 2 _ _).comp (Q.continuous.comp (continuous_id.sub continuous_const))
  have hO : IsOpen {x : EuclideanSpace ℝ (Fin n) | ‖(Q (x - a)).fst‖ < R / 2} :=
    isOpen_lt hT.norm continuous_const
  have hT1 := section5_local_trace_continuous n hn W hb hl _ u v hΓc hΓf ⟨_, hO, hΓO, hv⟩ hvu
  have hSm : MeasurableSet (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    (section5_vd_graph_measurableSet hhc a Q i).inter isClosed_frontier.measurableSet
  have hΓS : (fun t => a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) ''
      Metric.closedBall t₀ ρ ⊆ section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, hΓf ⟨t, ht, rfl⟩⟩
    show ‖(Q (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) - a)).fst‖ < R ∧
      (Q (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) - a)).snd =
        (if i = 0 then ε / 2 else -ε / 2) +
          h i (Q (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) - a)).fst
    rw [section5_vd_chart_point]
    exact ⟨mem_ball_zero_iff.mp (hR2 (hρR ht)), rfl⟩
  rw [← ae_restrict_iff' hΓc.measurableSet, Measure.restrict_restrict hΓc.measurableSet,
    Set.inter_eq_left.mpr hΓS]
  exact hT1

/-- The Robin face term, with the trace replaced by a representative continuous up to the face. -/
theorem section5_vd_face_term (hn : 2 ≤ n) {ε R c₁ c₂ : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hgeom : section3_graph_geometry R c₁ c₂ h)
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))}
    {hl : Geometry.has_lipschitz_boundary W}
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R)
    (u : ↥(Sobolev.h1_subspace W)) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContinuousOn v (closure (W : Set (EuclideanSpace ℝ (Fin n))) ∩
      {x | ‖(Q (x - a)).fst‖ < R / 2}))
    (hvu : v =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (i : Fin 2) {t₀ : EuclideanSpace ℝ (Fin (n - 1))} {ρ : ℝ} (hρ : 0 < ρ) (hball : ‖t₀‖ + ρ < R / 2)
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΨ : ∀ t, ρ < dist t t₀ →
      Ψ (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) = 0)
    (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) :
    ∫ x, (Section2.boundary_trace n hn W hb hl u x - g (Q (x - a)).fst) * Ψ x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g t) *
          Ψ (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) *
          Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) := by
  have hhc : ∀ i, ContinuousOn (h i) (Metric.ball 0 R) := fun i => (hgeom.1 i).2.2.continuousOn
  have hSm : MeasurableSet (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    (section5_vd_graph_measurableSet hhc a Q i).inter isClosed_frontier.measurableSet
  have h1 := section5_vd_face_trace_ae (hb := hb) (hl := hl) hn hε hc₁ hgeom hW u hv hvu i hρ hball
  have hae : ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))),
      (Section2.boundary_trace n hn W hb hl u x - g (Q (x - a)).fst) * Ψ x =
        (v x - g (Q (x - a)).fst) * Ψ x := by
    filter_upwards [h1, ae_restrict_mem hSm] with x hx hxS
    by_cases hxΓ : x ∈ (fun t => a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) ''
        Metric.closedBall t₀ ρ
    · rw [hx hxΓ]
    · obtain ⟨hxG, -⟩ := hxS
      have hxG' : (Q (x - a)).snd = (if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst := hxG.2
      obtain ⟨t, htdef⟩ : ∃ t, (Q (x - a)).fst = t := ⟨_, rfl⟩
      have hxp : x = a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) := by
        have h2 : Q (x - a) = WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t) := by
          rw [← htdef, ← hxG']; rfl
        rw [← h2, LinearIsometryEquiv.symm_apply_apply]; abel
      have hdist : ρ < dist t t₀ := by
        by_contra hle
        push_neg at hle
        exact hxΓ ⟨t, Metric.mem_closedBall.mpr hle, hxp.symm⟩
      rw [hxp, hΨ t hdist, mul_zero, mul_zero]
  rw [integral_congr_ae hae]
  have hface := (section3_face_integral n a Q ε R c₁ c₂ hε hc₁ h hgeom
    (W : Set (EuclideanSpace ℝ (Fin n))) hW i).1 (fun x => (v x - g (Q (x - a)).fst) * Ψ x)
  rw [hface]
  refine setIntegral_congr_fun measurableSet_ball fun t _ => ?_
  show (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) -
      g (Q (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) - a)).fst) *
      Ψ (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) *
      Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) = _
  rw [section5_vd_chart_point]
  rfl

end PaperFormalization.Internal
