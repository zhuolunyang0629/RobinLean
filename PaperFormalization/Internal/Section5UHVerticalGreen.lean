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

/-! Section 5 (Lemma 5.5), vertical derivative bound: Green's identity on the gap for constant fields (port of
`section5AffineBridge_green_gap` to `C¹` graphs) and the boundary-layer test functions. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

/-- Gauss-Green on the gap domain for a constant vector field in chart coordinates (port of
`section5AffineBridge_green_gap` to plain `C¹` graphs with the source geometry). -/
theorem section5_vd_green_gap {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψw : ∀ x : EuclideanSpace ℝ (Fin n), ‖(Q (x - a)).fst‖ = R → ψ x = 0)
    (b : EuclideanSpace ℝ (Fin (n - 1))) (bn : ℝ) :
    ∫ x in section3GapSet Set.univ a Q ε R h 0 R,
        fderiv ℝ ψ x (Q.symm (WithLp.toLp 2 (b, bn))) =
      (∫ t in ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        (bn - fderiv ℝ (h 0) t b) *
          ψ (a + Q.symm (WithLp.toLp 2 (t, ε / 2 + h 0 t)))) +
      ∫ t in ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        (fderiv ℝ (h 1) t b - bn) *
          ψ (a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + h 1 t))) := by
  classical
  let Λ : EuclideanSpace ℝ (Fin (n - 1)) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.toContinuousLinearMap
  have hΛ : ∀ p, Λ p = Q.symm (WithLp.toLp 2 p) := fun p => rfl
  let P : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → ℝ := fun p => ψ (a + Λ p)
  have hPc : ContDiff ℝ 1 P := hψ.comp (contDiff_const.add Λ.contDiff)
  have hPd : ∀ p v, fderiv ℝ P p v = fderiv ℝ ψ (a + Λ p) (Λ v) := fun p v => by
    have h1 : HasFDerivAt (fun p => a + Λ p) Λ p := Λ.hasFDerivAt.const_add a
    have h2 := (hψ.differentiable one_ne_zero (a + Λ p)).hasFDerivAt.comp p h1
    have h3 : fderiv ℝ P p = (fderiv ℝ ψ (a + Λ p)).comp Λ := h2.fderiv
    rw [h3]; rfl
  let lo : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => -ε / 2 + h 1 t
  let hi : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => ε / 2 + h 0 t
  have hlo : ContDiffOn ℝ 1 lo (ball 0 R) :=
    contDiffOn_const.add (hgeom.1 1).2.2
  have hhi : ContDiffOn ℝ 1 hi (ball 0 R) :=
    contDiffOn_const.add (hgeom.1 0).2.2
  have hflo : ∀ t, fderiv ℝ lo t = fderiv ℝ (h 1) t := fun t => fderiv_const_add _
  have hfhi : ∀ t, fderiv ℝ hi t = fderiv ℝ (h 0) t := fun t => fderiv_const_add _
  have hbd := section3_graph_sup_bounds hgeom
  have hM : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      |lo t| ≤ ε / 2 + max c₂ 0 ∧ |hi t| ≤ ε / 2 + max c₂ 0 := by
    intro t ht
    have h0 := abs_le.mp (hbd 0 ht).1
    have h1 := abs_le.mp (hbd 1 ht).1
    constructor <;> rw [abs_le] <;> constructor <;> simp only [lo, hi] <;> linarith
  have hL : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      ‖fderiv ℝ lo t‖ ≤ max c₂ 0 ∧ ‖fderiv ℝ hi t‖ ≤ max c₂ 0 := fun t ht => by
    rw [hflo, hfhi]; exact ⟨(hbd 1 ht).2, (hbd 0 ht).2⟩
  have hlt : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, lo t < hi t := by
    intro t ht
    have := section3_graph_gap_lower_bound (ε := ε) hc₁.le hgeom ht
    simp only [lo, hi]; linarith
  have hwall : ∀ t : EuclideanSpace ℝ (Fin (n - 1)), ‖t‖ = R → ∀ s, P (t, s) = 0 := by
    intro t ht s
    apply hψw
    simp [hΛ, ht]
  have key := section5AffineBridge_slab_green (M := ε / 2 + max c₂ 0) (C := max c₂ 0) hR hPc hlo
    hhi hM hL hlt hwall b bn
  set S : Set (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :=
    {p | ‖p.1‖ < R ∧ lo p.1 < p.2 ∧ p.2 < hi p.1} with hS
  have hSW : section3GapSet Set.univ a Q ε R h 0 R =
      (fun x => x - a) ⁻¹' ((fibreCoordinateEquiv Q) ⁻¹' S) := by
    ext x
    simp only [section3GapSet, mem_univ, true_and, mem_setOf_eq, mem_preimage,
      fibreCoordinateEquiv_apply, hS, lo, hi, sub_zero]
    constructor
    · rintro ⟨h1, h2, h3, -⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3, h1⟩
  have hint : ∫ x in section3GapSet Set.univ a Q ε R h 0 R,
        fderiv ℝ ψ x (Q.symm (WithLp.toLp 2 (b, bn))) =
      ∫ p in S, fderiv ℝ P p (b, bn) := by
    rw [hSW]
    have e1 := (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin n))) a
      ).setIntegral_preimage_emb (measurableEmbedding_subRight a)
      (fun y => fderiv ℝ ψ (y + a) (Q.symm (WithLp.toLp 2 (b, bn)))) ((fibreCoordinateEquiv Q) ⁻¹' S)
    simp only [sub_add_cancel] at e1
    rw [e1]
    refine Eq.trans ?_ (integral_fibreCoordinateEquiv Q (s := S) (fun p => fderiv ℝ P p (b, bn)))
    congr 1
    funext y
    rw [hPd]
    have : Λ (fibreCoordinateEquiv Q y) = y := by
      have e : WithLp.toLp 2 ((Q y).fst, (Q y).snd) = Q y := rfl
      show Q.symm (WithLp.toLp 2 ((Q y).fst, (Q y).snd)) = y
      rw [e, Q.symm_apply_apply]
    rw [this, add_comm]
    rfl
  rw [hint, key]
  simp only [P, Λ, hfhi, hflo, hlo, hhi]
  rfl

theorem section5_vd_chart_fst_hasFDerivAt (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x => (Q (x - a)).fst)
      ((WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap) x := by
  simpa [Function.comp_def] using
    (((WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const a))

theorem section5_vd_chart_snd_hasFDerivAt (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x => (Q (x - a)).snd)
      ((WithLp.sndL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap) x := by
  simpa [Function.comp_def] using
    (((WithLp.sndL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const a))

/-- Derivative of the test function `φ(t) F(ς (z - c - h t))` at a point over the chart ball. -/
theorem section5_vd_test_hasFDerivAt (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {R c ς : ℝ} {H φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {F : ℝ → ℝ}
    (hH : ContDiffOn ℝ 1 H (Metric.ball 0 R)) (hφ : ContDiff ℝ 1 φ) (hF : ContDiff ℝ 1 F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : (Q (x - a)).fst ∈ Metric.ball 0 R) :
    HasFDerivAt (fun x => φ (Q (x - a)).fst * F (ς * ((Q (x - a)).snd - (c + H (Q (x - a)).fst))))
      (F (ς * ((Q (x - a)).snd - (c + H (Q (x - a)).fst))) •
          ((fderiv ℝ φ (Q (x - a)).fst).comp
            ((WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap)) +
        φ (Q (x - a)).fst • ((deriv F (ς * ((Q (x - a)).snd - (c + H (Q (x - a)).fst))) * ς) •
          ((WithLp.sndL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap -
            (fderiv ℝ H (Q (x - a)).fst).comp
              ((WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap)))) x := by
  have hT := section5_vd_chart_fst_hasFDerivAt a Q x
  have hZ := section5_vd_chart_snd_hasFDerivAt a Q x
  have hHd : HasFDerivAt H (fderiv ℝ H (Q (x - a)).fst) (Q (x - a)).fst :=
    ((hH.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hφd : HasFDerivAt φ (fderiv ℝ φ (Q (x - a)).fst) (Q (x - a)).fst :=
    (hφ.differentiable one_ne_zero _).hasFDerivAt
  have h1 := hφd.comp x hT
  have h2 : HasFDerivAt (fun x => (Q (x - a)).snd - (c + H (Q (x - a)).fst))
      ((WithLp.sndL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap -
        (fderiv ℝ H (Q (x - a)).fst).comp
          ((WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap)) x :=
    hZ.sub ((hHd.comp x hT).const_add c)
  have h3 := (h2.const_mul ς)
  have hFd : HasDerivAt F (deriv F (ς * ((Q (x - a)).snd - (c + H (Q (x - a)).fst))))
      (ς * ((Q (x - a)).snd - (c + H (Q (x - a)).fst))) :=
    ((hF.differentiable one_ne_zero) _).hasDerivAt
  have h4 := hFd.comp_hasFDerivAt x h3
  refine (h1.mul h4).congr_fderiv ?_
  ext w
  first
  | (simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, ContinuousLinearMap.sub_apply, Function.comp_apply]; ring)
  | (simp; ring)
  | simp

/-- The derivative of the test function, applied to a vector. -/
theorem section5_vd_test_fderiv_apply (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {R c ς : ℝ} {H φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {F : ℝ → ℝ}
    (hH : ContDiffOn ℝ 1 H (Metric.ball 0 R)) (hφ : ContDiff ℝ 1 φ) (hF : ContDiff ℝ 1 F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : (Q (x - a)).fst ∈ Metric.ball 0 R) (w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun x => φ (Q (x - a)).fst * F (ς * ((Q (x - a)).snd - (c + H (Q (x - a)).fst)))) x w =
      F (ς * ((Q (x - a)).snd - (c + H (Q (x - a)).fst))) * fderiv ℝ φ (Q (x - a)).fst (Q w).fst +
        φ (Q (x - a)).fst * (deriv F (ς * ((Q (x - a)).snd - (c + H (Q (x - a)).fst))) * ς) *
          ((Q w).snd - fderiv ℝ H (Q (x - a)).fst (Q w).fst) := by
  rw [(section5_vd_test_hasFDerivAt a Q hH hφ hF hx).fderiv]
  have e1 : (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ)
      (Q.toContinuousLinearEquiv.toContinuousLinearMap w) = (Q w).fst := rfl
  have e2 : (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ)
      (Q.toContinuousLinearEquiv.toContinuousLinearMap w) = (Q w).snd := rfl
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, smul_eq_mul, e1, e2]
  ring

/-- The test function is `C¹` on the whole space when `φ` is supported inside the chart ball. -/
theorem section5_vd_test_contDiff (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {R c ς : ℝ} {H φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {F : ℝ → ℝ}
    (hH : ContDiffOn ℝ 1 H (Metric.ball 0 R)) (hφ : ContDiff ℝ 1 φ) (hF : ContDiff ℝ 1 F)
    (hs : tsupport φ ⊆ Metric.ball 0 R) :
    ContDiff ℝ 1 (fun x => φ (Q (x - a)).fst * F (ς * ((Q (x - a)).snd - (c + H (Q (x - a)).fst)))) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : (Q (x - a)).fst ∈ Metric.ball 0 R
  · have hT : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst) :=
      ((WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
        (contDiff_id.sub contDiff_const)
    have hZ : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).snd) :=
      ((WithLp.sndL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
        (contDiff_id.sub contDiff_const)
    have hHx : ContDiffAt ℝ 1 (fun x => H (Q (x - a)).fst) x :=
      (hH.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).comp x hT.contDiffAt
    exact (hφ.comp hT).contDiffAt.mul
      (hF.contDiffAt.comp x (contDiffAt_const.mul (hZ.contDiffAt.sub (contDiffAt_const.add hHx))))
  · have hx' : (Q (x - a)).fst ∉ tsupport φ := fun h => hx (hs h)
    have hT : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst :=
      (WithLp.continuous_fst 2 _ _).comp (Q.continuous.comp (continuous_id.sub continuous_const))
    have hev : (fun x => φ (Q (x - a)).fst * F (ς * ((Q (x - a)).snd - (c + H (Q (x - a)).fst))))
        =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hT.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport φ).isOpen_compl.mem_nhds hx')] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

end PaperFormalization.Internal
