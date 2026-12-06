module

public import PaperFormalization.Internal.Section5UHVerticalFace
public import PaperFormalization.Internal.Section5UHVerticalLayer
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

/-! Section 5 (Lemma 5.5), vertical derivative bound: support properties of the layer test functions (compact support, lateral collar,
values on the two faces). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

/-- The layer test function has compact support. -/
theorem section5_vd_layer_hasCompactSupport (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {ε R c₁ c₂ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hgeom : section3_graph_geometry R c₁ c₂ h)
    (i : Fin 2) {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hφsR : tsupport φ ⊆ Metric.ball 0 R) :
    HasCompactSupport (fun x => φ (Q (x - a)).fst * section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
      ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)))) := by
  set ς : ℝ := if i = 0 then 1 else -1 with hς
  set ci : ℝ := if i = 0 then ε / 2 else -ε / 2 with hci
  have hςabs : |ς| = 1 := by rw [hς]; split_ifs <;> norm_num
  have hci' : |ci| = ε / 2 := by
    rw [hci]
    by_cases hi0 : i = 0
    · rw [if_pos hi0]; exact abs_of_pos (by positivity)
    · rw [if_neg hi0, neg_div, abs_neg]; exact abs_of_pos (by positivity)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, φ (Q (x - a)).fst *
      section5VdLayer δ (ς * ((Q (x - a)).snd - (ci + h i (Q (x - a)).fst))) ≠ 0 → ‖x - a‖ ≤ M := by
    refine ⟨R + (ε / 2 + max c₂ 0 + 1 + 2 * δ), fun x hx => ?_⟩
    have hφx : φ (Q (x - a)).fst ≠ 0 := fun h0 => hx (by rw [h0, zero_mul])
    have hTx : (Q (x - a)).fst ∈ Metric.ball 0 R := hφsR (subset_tsupport _ hφx)
    have hLx : section5VdLayer δ (ς * ((Q (x - a)).snd - (ci + h i (Q (x - a)).fst))) ≠ 0 := fun h0 =>
      hx (by rw [h0, mul_zero])
    have hσ1 : ς * ((Q (x - a)).snd - (ci + h i (Q (x - a)).fst)) < 1 := by
      by_contra hge; push_neg at hge; exact hLx (section5VdLayer_of_ge hge)
    have hσ2 : -2 * δ < ς * ((Q (x - a)).snd - (ci + h i (Q (x - a)).fst)) := by
      by_contra hle; push_neg at hle; exact hLx (section5VdLayer_of_le hδ hle)
    have hhb := (section3_graph_sup_bounds hgeom i hTx).1
    have hzz : |(Q (x - a)).snd - (ci + h i (Q (x - a)).fst)| ≤ 1 + 2 * δ := by
      have : |ς * ((Q (x - a)).snd - (ci + h i (Q (x - a)).fst))| ≤ 1 + 2 * δ :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rwa [abs_mul, hςabs, one_mul] at this
    have h1 := abs_sub_abs_le_abs_sub (Q (x - a)).snd (ci + h i (Q (x - a)).fst)
    have h2 := abs_add_le ci (h i (Q (x - a)).fst)
    have hnorm : ‖x - a‖ ≤ ‖(Q (x - a)).fst‖ + |(Q (x - a)).snd| := by
      rw [← LinearIsometryEquiv.norm_map Q]
      exact section5_uh_toLp_norm_le _ _
    have := mem_ball_zero_iff.mp hTx
    linarith
  refine HasCompactSupport.intro (isCompact_closedBall a M) fun x hx => ?_
  by_contra hne
  exact hx (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hM x hne)

/-- The layer test function vanishes near the lateral wall. -/
theorem section5_vd_layer_collar {ε R δ : ℝ} (hR : 0 < R) {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (i : Fin 2)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hφ2 : tsupport φ ⊆ Metric.ball 0 (R / 2)) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : EuclideanSpace ℝ (Fin n), R - η ≤ ‖(Q (x - a)).fst‖ →
      (fun x => φ (Q (x - a)).fst * section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
        ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)))) x = 0 := by
  refine ⟨R / 2, by linarith, fun x hx => ?_⟩
  have : (Q (x - a)).fst ∉ tsupport φ := fun h' => by
    have := mem_ball_zero_iff.mp (hφ2 h'); linarith
  show φ (Q (x - a)).fst * section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
    ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst))) = 0
  rw [image_eq_zero_of_notMem_tsupport this, zero_mul]

/-- The layer test function equals `φ` on its own face. -/
theorem section5_vd_layer_face_value {ε δ : ℝ} (hδ : 0 < δ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (i : Fin 2)
    (φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (t : EuclideanSpace ℝ (Fin (n - 1))) :
    (fun x => φ (Q (x - a)).fst * section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
        ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)))) (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) = φ t := by
  show φ (Q (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) - a)).fst *
    section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
      ((Q (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) - a)).snd -
      ((if i = 0 then ε / 2 else -ε / 2) +
        h i (Q (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) - a)).fst))) = φ t
  rw [section5_vd_chart_point]
  show φ t * section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
    (((if i = 0 then ε / 2 else -ε / 2) + h i t) - ((if i = 0 then ε / 2 else -ε / 2) + h i t))) = φ t
  rw [sub_self, mul_zero, section5VdLayer_zero hδ, mul_one]

/-- The layer test function of face `i` vanishes on the other face. -/
theorem section5_vd_face_other_zero {ε R c₁ c₂ δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε / 4) (hc₁ : 0 < c₁)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hgeom : section3_graph_geometry R c₁ c₂ h)
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    (i j : Fin 2) (hj : j ≠ i) {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ section3Graph a Q ε R h j) :
    (fun x => φ (Q (x - a)).fst * section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
        ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)))) x = 0 := by
  obtain ⟨hxR, hxz⟩ := hx
  have hgap := section3_graph_gap_lower_bound (ε := ε) hc₁.le hgeom (mem_ball_zero_iff.mpr hxR)
  have hle : (if i = 0 then (1 : ℝ) else -1) *
      ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)) ≤ -ε := by
    have hxz' : (Q (x - a)).snd = (if j = 0 then ε / 2 else -ε / 2) + h j (Q (x - a)).fst := hxz
    rw [hxz']
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
    · exact absurd rfl hj
    · simp only [if_pos (rfl : (0 : Fin 2) = 0), eq_self_iff_true, ite_true, one_mul]
      simp only [if_neg (show (1 : Fin 2) ≠ 0 by decide), show ((1 : Fin 2) = 0) = False from by decide,
        ite_false]
      linarith
    · simp only [if_neg (show (1 : Fin 2) ≠ 0 by decide), show ((1 : Fin 2) = 0) = False from by decide, ite_false]
      simp only [if_pos (rfl : (0 : Fin 2) = 0), eq_self_iff_true, ite_true]
      linarith
    · exact absurd rfl hj
  have h0 := section5VdLayer_of_le (δ := δ) hδ (show (if i = 0 then (1 : ℝ) else -1) *
      ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)) ≤ -2 * δ by linarith)
  show φ (Q (x - a)).fst * section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
      ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst))) = 0
  rw [h0, mul_zero]

end PaperFormalization.Internal
