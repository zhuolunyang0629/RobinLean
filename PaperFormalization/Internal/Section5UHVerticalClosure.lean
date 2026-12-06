module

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

/-! Section 5 (Lemma 5.5), vertical derivative bound: points of the closure of the gap over the chart ball. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

theorem section5_vd_abs_sub_le (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have := abs_add_le a (-b)
  rwa [abs_neg, ← sub_eq_add_neg] at this

/-- A point of the closure of the gap over the chart ball that is not in the gap lies on a face. -/
theorem section5_vd_closure_gap_face {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {ε R : ℝ} {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hh : ∀ i, ContinuousOn (h i) (Metric.ball 0 R)) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closure (section3GapSet Set.univ a Q ε R h 0 R)) (hyR : ‖(Q (y - a)).fst‖ < R) :
    -ε / 2 + h 1 (Q (y - a)).fst ≤ (Q (y - a)).snd ∧
      (Q (y - a)).snd ≤ ε / 2 + h 0 (Q (y - a)).fst := by
  have hT : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst :=
    (WithLp.continuous_fst 2 _ _).comp (Q.continuous.comp (continuous_id.sub continuous_const))
  have hZ : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).snd :=
    (WithLp.continuous_snd 2 _ _).comp (Q.continuous.comp (continuous_id.sub continuous_const))
  set U := {x : EuclideanSpace ℝ (Fin n) | ‖(Q (x - a)).fst‖ < R}
  have hUo : IsOpen U := isOpen_lt hT.norm continuous_const
  have hhT : ∀ i, ContinuousOn (fun x => h i (Q (x - a)).fst) U := fun i =>
    (hh i).comp hT.continuousOn (fun x hx => mem_ball_zero_iff.mpr hx)
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    have ho : IsOpen (U ∩ (fun x => (Q (x - a)).snd - (-ε / 2 + h 1 (Q (x - a)).fst)) ⁻¹'
        Set.Iio 0) :=
      (hZ.continuousOn.sub (continuousOn_const.add (hhT 1))).isOpen_inter_preimage hUo isOpen_Iio
    have hmem : y ∈ U ∩ (fun x => (Q (x - a)).snd - (-ε / 2 + h 1 (Q (x - a)).fst)) ⁻¹' Set.Iio 0 := by
      refine ⟨hyR, ?_⟩
      show (Q (y - a)).snd - (-ε / 2 + h 1 (Q (y - a)).fst) < 0
      linarith
    obtain ⟨x, ⟨-, hx⟩, hxW⟩ := mem_closure_iff.mp hy _ ho hmem
    have hx' : (Q (x - a)).snd - (-ε / 2 + h 1 (Q (x - a)).fst) < 0 := hx
    have := hxW.2.2.1
    linarith
  · by_contra hlt
    rw [not_le] at hlt
    have ho : IsOpen (U ∩ (fun x => (ε / 2 + h 0 (Q (x - a)).fst) - (Q (x - a)).snd) ⁻¹'
        Set.Iio 0) :=
      ((continuousOn_const.add (hhT 0)).sub hZ.continuousOn).isOpen_inter_preimage hUo isOpen_Iio
    have hmem : y ∈ U ∩ (fun x => (ε / 2 + h 0 (Q (x - a)).fst) - (Q (x - a)).snd) ⁻¹' Set.Iio 0 := by
      refine ⟨hyR, ?_⟩
      show (ε / 2 + h 0 (Q (y - a)).fst) - (Q (y - a)).snd < 0
      linarith
    obtain ⟨x, ⟨-, hx⟩, hxW⟩ := mem_closure_iff.mp hy _ ho hmem
    have hx' : (ε / 2 + h 0 (Q (x - a)).fst) - (Q (x - a)).snd < 0 := hx
    have := hxW.2.2.2.1
    linarith

/-- The tangential coordinate is controlled on the closure of a clipped gap set. -/
theorem section5_vd_closure_gap_norm {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {ε R s : ℝ} {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closure (section3GapSet Set.univ a Q ε R h 0 s)) : ‖(Q (y - a)).fst‖ ≤ s := by
  have hT : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst :=
    (WithLp.continuous_fst 2 _ _).comp (Q.continuous.comp (continuous_id.sub continuous_const))
  have hsub : section3GapSet Set.univ a Q ε R h 0 s ⊆ {x | ‖(Q (x - a)).fst‖ ≤ s} := by
    intro x hx
    have := hx.2.2.2.2
    rw [sub_zero] at this
    exact this.le
  exact (isClosed_le hT.norm continuous_const).closure_subset_iff.mpr hsub hy

/-- Face points: a point of the closure of the gap, not in the gap, over the chart ball. -/
theorem section5_vd_closure_gap_eq_face {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {ε R : ℝ} {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hh : ∀ i, ContinuousOn (h i) (Metric.ball 0 R)) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closure (section3GapSet Set.univ a Q ε R h 0 R)) (hyR : ‖(Q (y - a)).fst‖ < R)
    (hyW : y ∉ section3GapSet Set.univ a Q ε R h 0 R) :
    ∃ i : Fin 2, y = a + Q.symm (WithLp.toLp 2 ((Q (y - a)).fst,
      (if i = 0 then ε / 2 else -ε / 2) + h i (Q (y - a)).fst)) := by
  obtain ⟨h1, h2⟩ := section5_vd_closure_gap_face hh hy hyR
  have hy' : y = a + Q.symm (WithLp.toLp 2 ((Q (y - a)).fst, (Q (y - a)).snd)) := by
    have : WithLp.toLp 2 ((Q (y - a)).fst, (Q (y - a)).snd) = Q (y - a) := rfl
    rw [this, LinearIsometryEquiv.symm_apply_apply]; abel
  rcases eq_or_lt_of_le h2 with h2' | h2'
  · refine ⟨0, ?_⟩
    simp only [if_true]
    rw [← h2']; exact hy'
  · rcases eq_or_lt_of_le h1 with h1' | h1'
    · refine ⟨1, ?_⟩
      simp only [show (1 : Fin 2) ≠ 0 by decide, if_false]
      rw [h1']; exact hy'
    · exact absurd ⟨trivial, hyR, h1', h2', by simpa using hyR⟩ hyW

end PaperFormalization.Internal
