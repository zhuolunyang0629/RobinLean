module

public import PaperFormalization.Internal.Section5UHVerticalPointwise
public import PaperFormalization.Internal.Section5UHVerticalLayerTest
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

/-! Section 5 (Lemma 5.5), vertical derivative bound: the bulk pairing of the layer test function with `∇V - c` is small. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

/-- The bulk pairing is small: Hölder continuity of `∇V` up to the face. -/
theorem section5_vd_face_bulk {ε R c₁ c₂ θ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hR : 0 < R)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hgeom : section3_graph_geometry R c₁ c₂ h)
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R)
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (i : Fin 2) {t₀ : EuclideanSpace ℝ (Fin (n - 1))} (ht₀ : ‖t₀‖ < R / 2)
    (D₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {H ρ₁ : ℝ} (hH : 0 ≤ H)
    (hhol : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), ‖(Q (x - a)).fst - t₀‖ < ρ₁ →
      ‖fderiv ℝ V x - D₀‖ ≤
        H * ‖x - (a + Q.symm (WithLp.toLp 2 (t₀, (if i = 0 then ε / 2 else -ε / 2) + h i t₀)))‖ ^ θ)
    {c : EuclideanSpace ℝ (Fin n)} (hc : c = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D₀)
    {φ φh : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {ρ Dφ : ℝ}
    (hφc : ContDiff ℝ 1 φ) (hφs : tsupport φ ⊆ Metric.closedBall t₀ ρ) (hφ0 : ∀ t, 0 ≤ φ t)
    (hφhc : ContDiff ℝ 1 φh) (hφhs : tsupport φh ⊆ Metric.closedBall t₀ (2 * ρ))
    (hφh0 : ∀ t, 0 ≤ φh t) (hφh1 : ∀ t ∈ Metric.closedBall t₀ ρ, φh t = 1)
    (hρ : 0 < ρ) (hρρ₁ : ρ < ρ₁) (hρball : ‖t₀‖ + 2 * ρ < R / 2)
    (hDφ : ∀ t, ‖fderiv ℝ φ t‖ ≤ Dφ) {δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε / 4) :
    ‖∫ x in (W : Set (EuclideanSpace ℝ (Fin n))),
        fderiv ℝ (fun x => φ (Q (x - a)).fst * section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
          ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)))) x
          (gradient V x - c)‖ ≤
      H * (2 * δ + (1 + c₂) * ρ) ^ θ * (2 * δ * (Dφ * ∫ t, φh t) + (1 + c₂) * ∫ t, φ t) := by
  set e := Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) with he
  set ς : ℝ := if i = 0 then 1 else -1 with hς
  set ci : ℝ := if i = 0 then ε / 2 else -ε / 2 with hci
  set σ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ς * ((Q (x - a)).snd - (ci + h i (Q (x - a)).fst))
    with hσ
  set Ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => φ (Q (x - a)).fst * section5VdLayer δ (σ x) with hΨ
  set Ψh : EuclideanSpace ℝ (Fin n) → ℝ := fun x => φh (Q (x - a)).fst * section5VdLayerInt δ (σ x) with hΨh
  set bnd : ℝ := H * (2 * δ + (1 + c₂) * ρ) ^ θ with hbnd
  have hbnd0 : 0 ≤ bnd := mul_nonneg hH (Real.rpow_nonneg (by positivity) _)
  have hς2 : ς * ς = 1 := by rw [hς]; split_ifs <;> norm_num
  have hςabs : |ς| = 1 := by rw [hς]; split_ifs <;> norm_num
  have hhc : ∀ j, ContinuousOn (h j) (Metric.ball 0 R) := fun j => (hgeom.1 j).2.2.continuousOn
  have hWo : IsOpen (W : Set (EuclideanSpace ℝ (Fin n))) := W.isOpen
  have hcb : ∀ r, r ≤ 2 * ρ → Metric.closedBall t₀ r ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2) := by
    intro r hr t ht
    rw [Metric.mem_closedBall, dist_eq_norm] at ht
    rw [mem_ball_zero_iff]
    have := norm_sub_norm_le t t₀
    linarith
  have hR2 : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by linarith)
  have hφsR : tsupport φ ⊆ Metric.ball 0 R := (hφs.trans (hcb ρ (by linarith))).trans hR2
  have hφhsR : tsupport φh ⊆ Metric.ball 0 R := (hφhs.trans (hcb (2 * ρ) le_rfl)).trans hR2
  have hφ2 : tsupport φ ⊆ Metric.ball 0 (R / 2) := hφs.trans (hcb ρ (by linarith))
  have hxW : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), (Q (x - a)).fst ∈ Metric.ball 0 R := by
    intro x hx
    rw [hW] at hx
    exact mem_ball_zero_iff.mpr hx.2.1
  have hσneg : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), σ x < 0 := by
    intro x hx
    rw [hW] at hx
    obtain ⟨-, -, h1, h2, -⟩ := hx
    show (if i = 0 then (1 : ℝ) else -1) *
      ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)) < 0
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · simp only [if_pos (rfl : (0 : Fin 2) = 0), eq_self_iff_true, ite_true, one_mul]
      linarith
    · simp only [if_neg (show (1 : Fin 2) ≠ 0 by decide), show ((1 : Fin 2) = 0) = False from by decide, ite_false]
      linarith
  -- smoothness of the two test functions
  have hH' : ContDiffOn ℝ 1 (h i) (Metric.ball 0 R) := (hgeom.1 i).2.2
  have hΨc : ContDiff ℝ 1 Ψ :=
    section5_vd_test_contDiff a Q (c := ci) (ς := ς) hH' hφc (section5VdLayer_contDiff δ) hφsR
  have hΨhc : ContDiff ℝ 1 Ψh :=
    section5_vd_test_contDiff a Q (c := ci) (ς := ς) hH' hφhc (section5VdLayerInt_contDiff δ) hφhsR
  have hF0 : ∀ r ≤ -ε, section5VdLayer δ r = 0 := fun r hr => section5VdLayer_of_le hδ (by linarith)
  have hF0' : ∀ r ≤ -ε, section5VdLayerInt δ r = 0 := fun r hr => section5VdLayerInt_of_le hδ (by linarith)
  -- derivative formulas on the gap
  have hDΨ : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), ∀ w,
      fderiv ℝ Ψ x w = section5VdLayer δ (σ x) * fderiv ℝ φ (Q (x - a)).fst (Q w).fst +
        φ (Q (x - a)).fst * (deriv (section5VdLayer δ) (σ x) * ς) *
          ((Q w).snd - fderiv ℝ (h i) (Q (x - a)).fst (Q w).fst) := fun x hx w =>
    section5_vd_test_fderiv_apply a Q (c := ci) (ς := ς) hH' hφc (section5VdLayer_contDiff δ) (hxW x hx) w
  have hQe : Q e = WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)) := by
    rw [he, LinearIsometryEquiv.apply_symm_apply]
  have hDΨh : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
      fderiv ℝ Ψh x e = φh (Q (x - a)).fst * section5VdLayer δ (σ x) * ς := by
    intro x hx
    have h1 := section5_vd_test_fderiv_apply a Q (c := ci) (ς := ς) hH' hφhc (section5VdLayerInt_contDiff δ) (hxW x hx) e
    rw [hQe] at h1
    rw [show fderiv ℝ Ψh x e = _ from h1, (section5VdLayerInt_hasDerivAt δ _).deriv]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_zero, mul_zero, zero_add, sub_zero, mul_one]
    ring
  have hDΨe : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
      fderiv ℝ Ψ x e = φ (Q (x - a)).fst * deriv (section5VdLayer δ) (σ x) * ς := by
    intro x hx
    rw [hDΨ x hx e, hQe]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_zero, mul_zero, zero_add, sub_zero, mul_one]
    ring
  -- integrability of derivatives (compact support)
  have hΨcs : HasCompactSupport Ψ := section5_vd_layer_hasCompactSupport a Q hε hδ hgeom i hφsR
  have hDΨi : ∀ w : EuclideanSpace ℝ (Fin n), Integrable (fun x => fderiv ℝ Ψ x w) := fun w =>
    ((hΨc.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hΨcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L w) (by simp))
  have hDΨhi : IntegrableOn (fun x => fderiv ℝ Ψh x e) (W : Set (EuclideanSpace ℝ (Fin n))) := by
    have hcont : Continuous (fun x => fderiv ℝ Ψh x e) :=
      (hΨhc.continuous_fderiv one_ne_zero).clm_apply continuous_const
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    refine (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 C)).mono_set ?_
    intro x hx
    rw [mem_closedBall_zero_iff]
    exact hC x hx
  have hGe : ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), fderiv ℝ Ψ x e =
      ς * ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, φ t := by
    have h1 := section5_vd_green_face hε hR hc₁ h hgeom a Q i hφc hφsR (section5VdLayer_contDiff δ) hF0 0 1
    rw [hW]
    refine h1.trans ?_
    congr 1
    refine setIntegral_congr_fun measurableSet_ball fun t _ => ?_
    simp [section5VdLayer_zero hδ]
  have hGh : ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), fderiv ℝ Ψh x e =
      ς * ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, φh t * section5VdLayerInt δ 0 := by
    have h1 := section5_vd_green_face hε hR hc₁ h hgeom a Q i hφhc hφhsR (section5VdLayerInt_contDiff δ) hF0' 0 1
    rw [hW]
    refine h1.trans ?_
    congr 1
    refine setIntegral_congr_fun measurableSet_ball fun t _ => ?_
    simp
  -- masses of the layer
  have hmass1 : ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), φ (Q (x - a)).fst * deriv (section5VdLayer δ) (σ x) =
      ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, φ t := by
    have : ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), φ (Q (x - a)).fst * deriv (section5VdLayer δ) (σ x) =
        ς * ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), fderiv ℝ Ψ x e := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hWo.measurableSet fun x hx => ?_
      rw [hDΨe x hx]
      calc φ (Q (x - a)).fst * deriv (section5VdLayer δ) (σ x)
          = φ (Q (x - a)).fst * deriv (section5VdLayer δ) (σ x) * (ς * ς) := by rw [hς2, mul_one]
        _ = ς * (φ (Q (x - a)).fst * deriv (section5VdLayer δ) (σ x) * ς) := by ring
    rw [this, hGe, ← mul_assoc, hς2, one_mul]
  have hmass2 : ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), φh (Q (x - a)).fst * section5VdLayer δ (σ x) =
      ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, φh t * section5VdLayerInt δ 0 := by
    have : ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), φh (Q (x - a)).fst * section5VdLayer δ (σ x) =
        ς * ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), fderiv ℝ Ψh x e := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hWo.measurableSet fun x hx => ?_
      rw [hDΨh x hx]
      calc φh (Q (x - a)).fst * section5VdLayer δ (σ x)
          = φh (Q (x - a)).fst * section5VdLayer δ (σ x) * (ς * ς) := by rw [hς2, mul_one]
        _ = ς * (φh (Q (x - a)).fst * section5VdLayer δ (σ x) * ς) := by ring
    rw [this, hGh, ← mul_assoc, hς2, one_mul]
  have hint_m1 : IntegrableOn (fun x => φ (Q (x - a)).fst * deriv (section5VdLayer δ) (σ x))
      (W : Set (EuclideanSpace ℝ (Fin n))) := by
    refine IntegrableOn.congr_fun (μ := volume) ((hDΨi e).integrableOn.const_mul ς) (fun x hx => ?_) hWo.measurableSet
    rw [hDΨe x hx]
    calc ς * (φ (Q (x - a)).fst * deriv (section5VdLayer δ) (σ x) * ς)
        = φ (Q (x - a)).fst * deriv (section5VdLayer δ) (σ x) * (ς * ς) := by ring
      _ = _ := by rw [hς2, mul_one]
  have hint_m2 : IntegrableOn (fun x => φh (Q (x - a)).fst * section5VdLayer δ (σ x))
      (W : Set (EuclideanSpace ℝ (Fin n))) := by
    refine IntegrableOn.congr_fun (μ := volume) (hDΨhi.const_mul ς) (fun x hx => ?_) hWo.measurableSet
    rw [hDΨh x hx]
    calc ς * (φh (Q (x - a)).fst * section5VdLayer δ (σ x) * ς)
        = φh (Q (x - a)).fst * section5VdLayer δ (σ x) * (ς * ς) := by ring
      _ = _ := by rw [hς2, mul_one]
  -- the pointwise bound on the gap
  have hpt : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
      ‖fderiv ℝ Ψ x (gradient V x - c)‖ ≤
        bnd * (Dφ * (φh (Q (x - a)).fst * section5VdLayer δ (σ x)) +
          (1 + c₂) * (φ (Q (x - a)).fst * deriv (section5VdLayer δ) (σ x))) := by
    intro x hx
    rw [hDΨ x hx, Real.norm_eq_abs]
    exact section5_vd_face_pointwise hθ hc₂ hH hδ hρ hρρ₁ hgeom i (hR2 (mem_ball_zero_iff.mpr ht₀)) D₀ hhol hc
      hφs hφ0 hφh0 hφh1 hDφ hx (hxW x hx) (hσneg x hx)
  -- integrate the pointwise bound
  have hbulk : ‖∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), fderiv ℝ Ψ x (gradient V x - c)‖ ≤
      bnd * (Dφ * (∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, φh t * section5VdLayerInt δ 0) +
        (1 + c₂) * ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, φ t) := by
    rw [← hmass1, ← hmass2, ← integral_const_mul, ← integral_const_mul, ← integral_add,
      ← integral_const_mul]
    · refine norm_integral_le_of_norm_le ?_ ?_
      · exact (((hint_m2.const_mul Dφ).add (hint_m1.const_mul (1 + c₂))).const_mul bnd)
      · filter_upwards [ae_restrict_mem hWo.measurableSet] with x hx
        exact hpt x hx
    · exact hint_m2.const_mul Dφ
    · exact hint_m1.const_mul (1 + c₂)
  refine hbulk.trans ?_
  have hball_out : ∀ t ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, φ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h' => ht (hφsR h')
  have hm1 : ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, φ t = ∫ t, φ t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hball_out
  have hm2 : ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, φh t * section5VdLayerInt δ 0 ≤
      2 * δ * ∫ t, φh t := by
    rw [integral_mul_const, setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
      image_eq_zero_of_notMem_tsupport fun h' => ht (hφhsR h'))]
    have h0 : 0 ≤ ∫ t, φh t := integral_nonneg hφh0
    have := section5VdLayerInt_zero_le hδ
    nlinarith
  rw [hm1]
  have hD0 : 0 ≤ Dφ := (norm_nonneg _).trans (hDφ 0)
  have : Dφ * (∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, φh t * section5VdLayerInt δ 0) ≤
      2 * δ * (Dφ * ∫ t, φh t) := by nlinarith
  rw [hbnd]
  exact mul_le_mul_of_nonneg_left (by linarith) hbnd0

end PaperFormalization.Internal
