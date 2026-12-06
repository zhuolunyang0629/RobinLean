module

public import PaperFormalization.Internal.Section5UHVerticalLayer
public import PaperFormalization.Internal.Section5UHVerticalClosure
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

/-! Section 5 (Lemma 5.5), vertical derivative bound: pointwise bound of the bulk pairing in the boundary layer. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

/-- The pointwise bound of the bulk pairing (boundary layer at depth `≤ 2δ`, tangential radius `ρ`). -/
theorem section5_vd_face_pointwise {ε R c₁ c₂ θ H ρ ρ₁ Dφ δ : ℝ} (hθ : 0 < θ) (hc₂ : 0 < c₂) (hH : 0 ≤ H)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hρρ₁ : ρ < ρ₁)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hgeom : section3_graph_geometry R c₁ c₂ h)
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {W : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (i : Fin 2) {t₀ : EuclideanSpace ℝ (Fin (n - 1))} (ht₀R : t₀ ∈ Metric.ball 0 R)
    (D₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hhol : ∀ x ∈ W, ‖(Q (x - a)).fst - t₀‖ < ρ₁ →
      ‖fderiv ℝ V x - D₀‖ ≤
        H * ‖x - (a + Q.symm (WithLp.toLp 2 (t₀, (if i = 0 then ε / 2 else -ε / 2) + h i t₀)))‖ ^ θ)
    {c : EuclideanSpace ℝ (Fin n)} (hc : c = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D₀)
    {φ φh : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hφs : tsupport φ ⊆ Metric.closedBall t₀ ρ) (hφ0 : ∀ t, 0 ≤ φ t)
    (hφh0 : ∀ t, 0 ≤ φh t) (hφh1 : ∀ t ∈ Metric.closedBall t₀ ρ, φh t = 1)
    (hDφ : ∀ t, ‖fderiv ℝ φ t‖ ≤ Dφ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ W)
    (hxR : (Q (x - a)).fst ∈ Metric.ball 0 R)
    (hσneg : (if i = 0 then (1 : ℝ) else -1) *
      ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)) < 0) :
    |section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
        ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst))) *
        fderiv ℝ φ (Q (x - a)).fst (Q (gradient V x - c)).fst +
      φ (Q (x - a)).fst * (deriv (section5VdLayer δ) ((if i = 0 then (1 : ℝ) else -1) *
        ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst))) *
          (if i = 0 then (1 : ℝ) else -1)) *
        ((Q (gradient V x - c)).snd - fderiv ℝ (h i) (Q (x - a)).fst (Q (gradient V x - c)).fst)| ≤
      H * (2 * δ + (1 + c₂) * ρ) ^ θ *
        (Dφ * (φh (Q (x - a)).fst * section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
          ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)))) +
        (1 + c₂) * (φ (Q (x - a)).fst * deriv (section5VdLayer δ) ((if i = 0 then (1 : ℝ) else -1) *
          ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst))))) := by
  set ς : ℝ := if i = 0 then 1 else -1 with hς
  set ci : ℝ := if i = 0 then ε / 2 else -ε / 2 with hci
  set σx : ℝ := ς * ((Q (x - a)).snd - (ci + h i (Q (x - a)).fst)) with hσdef
  set bnd : ℝ := H * (2 * δ + (1 + c₂) * ρ) ^ θ with hbnd
  have hbnd0 : 0 ≤ bnd := mul_nonneg hH (Real.rpow_nonneg (by positivity) _)
  have hςabs : |ς| = 1 := by rw [hς]; split_ifs <;> norm_num
  rw [← Real.norm_eq_abs]
  have hσx := hσneg
  have hL0 := section5VdLayer_nonneg δ σx
  have hL'0 := section5VdLayer_deriv_nonneg hδ hσx
  have hD0 : 0 ≤ Dφ := (norm_nonneg _).trans (hDφ 0)
  have hRHS0 : 0 ≤ bnd * (Dφ * (φh (Q (x - a)).fst * section5VdLayer δ σx) +
      (1 + c₂) * (φ (Q (x - a)).fst * deriv (section5VdLayer δ) σx)) := by
    have := hφh0 (Q (x - a)).fst
    have := hφ0 (Q (x - a)).fst
    positivity
  by_cases hσ2 : σx < -2 * δ
  · refine le_trans (le_of_eq ?_) hRHS0
    rw [section5VdLayer_of_le hδ hσ2.le, section5VdLayer_deriv_of_lt hδ hσ2]
    simp
  by_cases hTρ : ρ < ‖(Q (x - a)).fst - t₀‖
  · have hnot : (Q (x - a)).fst ∉ tsupport φ := fun h' => by
      have := hφs h'
      rw [Metric.mem_closedBall, dist_eq_norm] at this
      linarith
    have hD : fderiv ℝ φ (Q (x - a)).fst = 0 :=
      image_eq_zero_of_notMem_tsupport fun h' => hnot (tsupport_fderiv_subset ℝ h')
    refine le_trans (le_of_eq ?_) hRHS0
    rw [image_eq_zero_of_notMem_tsupport hnot, hD]
    simp
  push_neg at hσ2 hTρ
  set w := gradient V x - c with hw
  have hwn : ‖w‖ = ‖fderiv ℝ V x - D₀‖ := by
    have : w = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ V x - D₀) := by
      rw [hw, hc, map_sub]; rfl
    rw [this, LinearIsometryEquiv.norm_map]
  have hdist : ‖x - (a + Q.symm (WithLp.toLp 2 (t₀, ci + h i t₀)))‖ ≤ 2 * δ + (1 + c₂) * ρ := by
    have heq : x - (a + Q.symm (WithLp.toLp 2 (t₀, ci + h i t₀))) =
        Q.symm (WithLp.toLp 2 ((Q (x - a)).fst - t₀, (Q (x - a)).snd - (ci + h i t₀))) := by
      apply Q.injective
      rw [LinearIsometryEquiv.apply_symm_apply, show x - (a + Q.symm (WithLp.toLp 2 (t₀, ci + h i t₀))) =
        (x - a) - Q.symm (WithLp.toLp 2 (t₀, ci + h i t₀)) by abel, map_sub,
        LinearIsometryEquiv.apply_symm_apply]
      rfl
    rw [heq, LinearIsometryEquiv.norm_map]
    refine (section5_uh_toLp_norm_le _ _).trans ?_
    have hlip := section5_uh_graph_lipschitz hgeom hc₂ i hxR ht₀R
    have hσabs : |(Q (x - a)).snd - (ci + h i (Q (x - a)).fst)| ≤ 2 * δ := by
      have : |σx| ≤ 2 * δ := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [hσdef, abs_mul, hςabs, one_mul] at this
      exact this
    have hc2ρ := mul_le_mul_of_nonneg_left hTρ hc₂.le
    have : |(Q (x - a)).snd - (ci + h i t₀)| ≤ 2 * δ + c₂ * ρ := by
      have e1 : (Q (x - a)).snd - (ci + h i t₀) = ((Q (x - a)).snd - (ci + h i (Q (x - a)).fst)) +
          (h i (Q (x - a)).fst - h i t₀) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      linarith
    linarith
  have hwbnd : ‖w‖ ≤ bnd := by
    rw [hwn]
    refine (hhol x hx (lt_of_le_of_lt hTρ hρρ₁)).trans ?_
    rw [hbnd]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hθ.le) hH
  have hfst : ‖(Q w).fst‖ ≤ ‖w‖ := by
    rw [← LinearIsometryEquiv.norm_map Q w, WithLp.prod_norm_eq_of_L2]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hsnd' : |(Q w).snd| ≤ ‖w‖ := by
    rw [← LinearIsometryEquiv.norm_map Q w, WithLp.prod_norm_eq_of_L2, ← Real.norm_eq_abs]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have hDh : ‖fderiv ℝ (h i) (Q (x - a)).fst‖ ≤ c₂ := section3_graph_deriv_norm_le hgeom hc₂ i hxR
  have hφh1' : φh (Q (x - a)).fst = 1 :=
    hφh1 _ (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hTρ)
  have t1 : |section5VdLayer δ σx * fderiv ℝ φ (Q (x - a)).fst (Q w).fst| ≤
      bnd * (Dφ * (φh (Q (x - a)).fst * section5VdLayer δ σx)) := by
    rw [abs_mul, abs_of_nonneg hL0, hφh1', one_mul]
    have h1 := (fderiv ℝ φ (Q (x - a)).fst).le_opNorm (Q w).fst
    rw [Real.norm_eq_abs] at h1
    have h2 : |fderiv ℝ φ (Q (x - a)).fst (Q w).fst| ≤ Dφ * bnd :=
      h1.trans (mul_le_mul (hDφ _) (hfst.trans hwbnd) (norm_nonneg _) hD0)
    calc section5VdLayer δ σx * |fderiv ℝ φ (Q (x - a)).fst (Q w).fst| ≤ section5VdLayer δ σx * (Dφ * bnd) :=
          mul_le_mul_of_nonneg_left h2 hL0
      _ = bnd * (Dφ * section5VdLayer δ σx) := by ring
  have t2 : |φ (Q (x - a)).fst * (deriv (section5VdLayer δ) σx * ς) *
      ((Q w).snd - fderiv ℝ (h i) (Q (x - a)).fst (Q w).fst)| ≤
      bnd * ((1 + c₂) * (φ (Q (x - a)).fst * deriv (section5VdLayer δ) σx)) := by
    rw [abs_mul, abs_mul, abs_mul, hςabs, mul_one, abs_of_nonneg (hφ0 _), abs_of_nonneg hL'0]
    have h3 : |(Q w).snd - fderiv ℝ (h i) (Q (x - a)).fst (Q w).fst| ≤ (1 + c₂) * bnd := by
      refine (section5_vd_abs_sub_le _ _).trans ?_
      have h1 := (fderiv ℝ (h i) (Q (x - a)).fst).le_opNorm (Q w).fst
      rw [Real.norm_eq_abs] at h1
      have h4 : ‖fderiv ℝ (h i) (Q (x - a)).fst‖ * ‖(Q w).fst‖ ≤ c₂ * bnd :=
        mul_le_mul hDh (hfst.trans hwbnd) (norm_nonneg _) hc₂.le
      have h6 := hsnd'.trans hwbnd
      linarith
    have h5 := mul_nonneg (hφ0 (Q (x - a)).fst) hL'0
    calc φ (Q (x - a)).fst * deriv (section5VdLayer δ) σx *
          |(Q w).snd - fderiv ℝ (h i) (Q (x - a)).fst (Q w).fst| ≤
        φ (Q (x - a)).fst * deriv (section5VdLayer δ) σx * ((1 + c₂) * bnd) :=
          mul_le_mul_of_nonneg_left h3 h5
      _ = bnd * ((1 + c₂) * (φ (Q (x - a)).fst * deriv (section5VdLayer δ) σx)) := by ring
  rw [Real.norm_eq_abs, mul_add]
  refine (abs_add_le _ _).trans ?_
  linarith

end PaperFormalization.Internal
