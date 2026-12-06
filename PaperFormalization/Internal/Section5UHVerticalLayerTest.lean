module

public import PaperFormalization.Internal.Section5UHVerticalLayerSupport
public import PaperFormalization.Internal.Section5UHVerticalTrace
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

/-! Section 5 (Lemma 5.5), vertical derivative bound: the weak Robin identity for the layer test functions. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

/-- The Robin face sum for a test function equal to `φ` on face `i` and vanishing on the other face. -/
theorem section5_vd_face_sum (hn : 2 ≤ n) {ε R c₁ c₂ γ : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hgeom : section3_graph_geometry R c₁ c₂ h)
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))}
    {hl : Geometry.has_lipschitz_boundary W}
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R)
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContinuousOn v (closure (W : Set (EuclideanSpace ℝ (Fin n))) ∩
      {x | ‖(Q (x - a)).fst‖ < R / 2}))
    (hvu : v =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (i : Fin 2) {t₀ : EuclideanSpace ℝ (Fin (n - 1))} {ρ : ℝ} (hρ : 0 < ρ) (hball : ‖t₀‖ + ρ < R / 2)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΨp : ∀ t, Ψ (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) = φ t)
    (hΨρ : ∀ t, ρ < dist t t₀ → φ t = 0)
    (hΨo : ∀ j, j ≠ i → ∀ x ∈ section3Graph a Q ε R h j, Ψ x = 0) :
    (∑ j : Fin 2, γ⁻¹ * ∫ x, (Section2.boundary_trace n hn W hb hl u x - g j (Q (x - a)).fst) * Ψ x
      ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (section3Graph a Q ε R h j ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))) =
      γ⁻¹ * ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t) * φ t *
          Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) := by
  have hfi := section5_vd_face_term (hb := hb) (hl := hl) hn hε hc₁ hgeom hW u hv hvu i (t₀ := t₀) hρ hball
    (Ψ := Ψ) (fun t ht => by rw [hΨp]; exact hΨρ t ht) (g i)
  have hface : ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t) *
        Ψ (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) *
        Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) =
      ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t) * φ t *
          Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) := by
    refine setIntegral_congr_fun measurableSet_ball fun t _ => ?_
    simp only [hΨp]
  have h0 : ∀ j ∈ (Finset.univ : Finset (Fin 2)), j ≠ i →
      γ⁻¹ * ∫ x, (Section2.boundary_trace n hn W hb hl u x - g j (Q (x - a)).fst) * Ψ x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (section3Graph a Q ε R h j ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
    intro j _ hj
    have hz : ∫ x, (Section2.boundary_trace n hn W hb hl u x - g j (Q (x - a)).fst) * Ψ x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (section3Graph a Q ε R h j ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hΨo j hj x hx.1, mul_zero]
    rw [hz, mul_zero]
  rw [Finset.sum_eq_single i h0 (fun h' => absurd (Finset.mem_univ i) h'), hfi, hface]

/-- The weak Robin identity for the layer test function. -/
theorem section5_vd_face_weak (hn : 2 ≤ n) {ε R c₁ c₂ γ : ℝ} (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hgeom : section3_graph_geometry R c₁ c₂ h)
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))}
    {hl : Geometry.has_lipschitz_boundary W}
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R)
    {g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    {u : ↥(Sobolev.h1_subspace W)}
    (hrob : section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContinuousOn v (closure (W : Set (EuclideanSpace ℝ (Fin n))) ∩
      {x | ‖(Q (x - a)).fst‖ < R / 2}))
    (hvu : v =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (i : Fin 2) {t₀ : EuclideanSpace ℝ (Fin (n - 1))}
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {ρ δ : ℝ}
    (hφc : ContDiff ℝ 1 φ) (hφs : tsupport φ ⊆ Metric.closedBall t₀ ρ)
    (hρ : 0 < ρ) (hρball : ‖t₀‖ + 2 * ρ < R / 2) (hδ : 0 < δ) (hδε : δ < ε / 4) :
    IntegrableOn (fun x => fderiv ℝ (fun x => φ (Q (x - a)).fst * section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
        ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)))) x (u.val.snd x))
      (W : Set (EuclideanSpace ℝ (Fin n))) ∧
    (∫ x, fderiv ℝ (fun x => φ (Q (x - a)).fst * section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
        ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)))) x (u.val.snd x)
        ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) +
      γ⁻¹ * ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t) * φ t *
          Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) = 0 := by
  have hcb : ∀ r, r ≤ 2 * ρ → Metric.closedBall t₀ r ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2) := by
    intro r hr t ht
    rw [Metric.mem_closedBall, dist_eq_norm] at ht
    rw [mem_ball_zero_iff]
    have := norm_sub_norm_le t t₀
    linarith
  have hφ2 : tsupport φ ⊆ Metric.ball 0 (R / 2) := hφs.trans (hcb ρ (by linarith))
  have hφsR : tsupport φ ⊆ Metric.ball 0 R := hφ2.trans (Metric.ball_subset_ball (by linarith))
  have hΨc := section5_vd_test_contDiff a Q (c := if i = 0 then ε / 2 else -ε / 2)
    (ς := if i = 0 then (1 : ℝ) else -1) (hgeom.1 i).2.2 hφc (section5VdLayer_contDiff δ) hφsR
  have hΨcs := section5_vd_layer_hasCompactSupport a Q hε hδ hgeom i hφsR
  obtain ⟨hint1, -, hid⟩ := section3_robin_c1_tests n hn W hb hl a Q ε R γ h g u hrob _ hΨc hΨcs
    (section5_vd_layer_collar (ε := ε) (δ := δ) hR i hφ2)
  refine ⟨hint1, ?_⟩
  have hsum := section5_vd_face_sum (γ := γ) (hb := hb) (hl := hl) (t₀ := t₀) hn hε hc₁ hgeom hW g u hv hvu i hρ
    (by linarith) (section5_vd_layer_face_value hδ a Q h i φ)
    (fun t ht => image_eq_zero_of_notMem_tsupport fun h' => by
      have := hφs h'; rw [Metric.mem_closedBall] at this; linarith)
    (fun j hj x hx => section5_vd_face_other_zero hδ hδε hc₁ hgeom i j hj hx)
  rw [← hsum]
  exact hid

end PaperFormalization.Internal
