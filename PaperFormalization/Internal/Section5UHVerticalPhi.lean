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

/-! Section 5 (Lemma 5.5), vertical derivative bound: the face residual (continuity and bump integrals). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

theorem section5_vd_inner_e (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) :
    inner ℝ c (Q.symm (WithLp.toLp 2 (b, z))) = inner ℝ (Q c).fst b + (Q c).snd * z := by
  rw [← LinearIsometryEquiv.inner_map_map Q, LinearIsometryEquiv.apply_symm_apply,
    WithLp.prod_inner_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [real_inner_eq_re_inner, RCLike.inner_apply]
  simp [mul_comm]

/-- Continuity of products with a function supported in an open set (general dimension). -/
theorem section5_vd_continuous_mul_of_tsupport' {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {ψ g : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Continuous ψ) (hs : tsupport ψ ⊆ U)
    (hg : ContinuousOn g U) : Continuous (fun x => ψ x * g x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact hψ.continuousAt.mul (hg.continuousAt (hU.mem_nhds hx))
  · have hx' : x ∉ tsupport ψ := fun h => hx (hs h)
    have : (fun x => ψ x * g x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx'] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact continuousAt_const.congr this.symm

/-- Splitting the bump average of the face residual. -/
theorem section5_vd_face_Phi_integral {ε R c₁ c₂ γ : ℝ} (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hgeom : section3_graph_geometry R c₁ c₂ h)
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : W = section3GapSet Set.univ a Q ε R h 0 R)
    {g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hgc : ∀ i, ContinuousOn (g i) (Metric.ball 0 R))
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContinuousOn v (closure W ∩ {x | ‖(Q (x - a)).fst‖ < R / 2}))
    (i : Fin 2) (D₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {t₀ : EuclideanSpace ℝ (Fin (n - 1))}
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {ρ : ℝ} (hφc : ContDiff ℝ 1 φ)
    (hφs : tsupport φ ⊆ Metric.closedBall t₀ ρ) (hρ : 0 < ρ) (hρball : ‖t₀‖ + 2 * ρ < R / 2) :
    ∫ t, φ t * (D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) -
        Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ)))) +
      (if i = 0 then (1 : ℝ) else -1) *
        (γ⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) *
          (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t))) =
      (∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        (D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) -
          D₀ (Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ))))) * φ t) +
      (if i = 0 then (1 : ℝ) else -1) * γ⁻¹ *
        ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
          (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t) * φ t *
            Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) := by
  set e := Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) with he
  set ς : ℝ := if i = 0 then 1 else -1 with hς
  set ci : ℝ := if i = 0 then ε / 2 else -ε / 2 with hci
  set p : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) := fun t =>
    a + Q.symm (WithLp.toLp 2 (t, ci + h i t)) with hp
  set τ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) := fun t =>
    Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ))) with hτ
  set s : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) with hs
  set I := ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, (v (p t) - g i t) * φ t * s t
    with hI
  have hhc : ∀ j, ContinuousOn (h j) (Metric.ball 0 R) := fun j => (hgeom.1 j).2.2.continuousOn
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
  have hφ2 : tsupport φ ⊆ Metric.ball 0 (R / 2) := hφs.trans (hcb ρ (by linarith))
  have hpW : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2),
      p t ∈ closure W ∩ {x | ‖(Q (x - a)).fst‖ < R / 2} := by
    intro t ht
    refine ⟨?_, ?_⟩
    · have := section5_vd_face_mem_frontier hε hc₁ hgeom a Q i (hR2 ht)
      rw [← hW] at this
      exact frontier_subset_closure this
    · simp only [Set.mem_setOf_eq, hp, section5_vd_chart_point]
      exact mem_ball_zero_iff.mp ht
  have hpc : ContinuousOn p (Metric.ball 0 R) := by
    have : ContinuousOn (fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
        WithLp.toLp 2 (t, ci + h i t)) (Metric.ball 0 R) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_id.prodMk (continuousOn_const.add (hhc i)))
    exact continuousOn_const.add (Q.symm.continuous.comp_continuousOn this)
  have hDh : ContinuousOn (fun t => fderiv ℝ (h i) t) (Metric.ball 0 R) :=
    (hgeom.1 i).2.2.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hτc : ContinuousOn τ (Metric.ball 0 R) := by
    have hg' : ContinuousOn (gradient (h i)) (Metric.ball 0 R) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n - 1)))).symm.continuous.comp_continuousOn hDh
    have : ContinuousOn (fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
        WithLp.toLp 2 (gradient (h i) t, (0 : ℝ))) (Metric.ball 0 R) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.continuous.comp_continuousOn
        (hg'.prodMk continuousOn_const)
    exact Q.symm.continuous.comp_continuousOn this
  have hsc : ContinuousOn s (Metric.ball 0 R) :=
    (continuousOn_const.add (hDh.norm.pow 2)).sqrt
  have hφcs : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall t₀ ρ) ((subset_tsupport φ).trans hφs)
  have hJi : Integrable (fun t => φ t * D₀ (e - τ t)) :=
    (section5_vd_continuous_mul_of_tsupport' Metric.isOpen_ball hφc.continuous hφsR
      (D₀.continuous.comp_continuousOn (continuousOn_const.sub hτc))).integrable_of_hasCompactSupport
      hφcs.mul_right
  have hIi : Integrable (fun t => φ t * (s t * (v (p t) - g i t))) :=
    (section5_vd_continuous_mul_of_tsupport' Metric.isOpen_ball hφc.continuous hφ2
      ((hsc.mono hR2).mul ((hv.comp (hpc.mono hR2) hpW).sub ((hgc i).mono hR2)))).integrable_of_hasCompactSupport
      hφcs.mul_right
  have hball_out : ∀ t ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, φ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h' => ht (hφsR h')
  have hJ : ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, (D₀ e - D₀ (τ t)) * φ t =
      ∫ t, φ t * D₀ (e - τ t) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by rw [hball_out t ht, mul_zero])]
    congr 1; funext t; rw [map_sub]; ring
  have hI' : I = ∫ t, φ t * (s t * (v (p t) - g i t)) := by
    rw [hI, setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by rw [hball_out t ht]; ring)]
    congr 1; funext t; ring
  have hΦint : ∫ t, φ t * (D₀ (e - τ t) + ς * (γ⁻¹ * s t * (v (p t) - g i t))) =
      (∫ t, φ t * D₀ (e - τ t)) + ς * γ⁻¹ * ∫ t, φ t * (s t * (v (p t) - g i t)) := by
    rw [← integral_const_mul, ← integral_add hJi (hIi.const_mul _)]
    congr 1; funext t; ring
  (rw [hΦint, ← hJ, ← hI']) <;> rfl

/-- Continuity of the face residual on the half ball. -/
theorem section5_vd_face_Phi_cont {ε R c₁ c₂ γ : ℝ} (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hgeom : section3_graph_geometry R c₁ c₂ h)
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : W = section3GapSet Set.univ a Q ε R h 0 R)
    {g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hgc : ∀ i, ContinuousOn (g i) (Metric.ball 0 R))
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContinuousOn v (closure W ∩ {x | ‖(Q (x - a)).fst‖ < R / 2}))
    (i : Fin 2) (D₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ContinuousOn (fun t => D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) -
        Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ)))) +
      (if i = 0 then (1 : ℝ) else -1) *
        (γ⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) *
          (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t))) (Metric.ball 0 (R / 2)) := by
  have hhc : ∀ j, ContinuousOn (h j) (Metric.ball 0 R) := fun j => (hgeom.1 j).2.2.continuousOn
  have hR2 : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by linarith)
  have hpc : ContinuousOn (fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
      a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) (Metric.ball 0 R) := by
    have : ContinuousOn (fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
        WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) (Metric.ball 0 R) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_id.prodMk (continuousOn_const.add (hhc i)))
    exact continuousOn_const.add (Q.symm.continuous.comp_continuousOn this)
  have hpW : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2),
      a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) ∈
        closure W ∩ {x | ‖(Q (x - a)).fst‖ < R / 2} := by
    intro t ht
    refine ⟨?_, ?_⟩
    · have := section5_vd_face_mem_frontier hε hc₁ hgeom a Q i (hR2 ht)
      rw [← hW] at this
      exact frontier_subset_closure this
    · show ‖(Q (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) - a)).fst‖ < R / 2
      rw [section5_vd_chart_point]
      exact mem_ball_zero_iff.mp ht
  have hDh : ContinuousOn (fun t => fderiv ℝ (h i) t) (Metric.ball 0 R) :=
    (hgeom.1 i).2.2.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hτc : ContinuousOn (fun t => Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ))))
      (Metric.ball 0 R) := by
    have hg' : ContinuousOn (gradient (h i)) (Metric.ball 0 R) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n - 1)))).symm.continuous.comp_continuousOn hDh
    have : ContinuousOn (fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
        WithLp.toLp 2 (gradient (h i) t, (0 : ℝ))) (Metric.ball 0 R) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.continuous.comp_continuousOn
        (hg'.prodMk continuousOn_const)
    exact Q.symm.continuous.comp_continuousOn this
  have hsc : ContinuousOn (fun t => Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) (Metric.ball 0 R) :=
    (continuousOn_const.add (hDh.norm.pow 2)).sqrt
  have h1 : ContinuousOn (fun t => D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) -
      Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ))))) (Metric.ball 0 (R / 2)) :=
    D₀.continuous.comp_continuousOn (continuousOn_const.sub (hτc.mono hR2))
  have h2 : ContinuousOn (fun t => v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))))
      (Metric.ball 0 (R / 2)) :=
    hv.comp (hpc.mono hR2) hpW
  exact h1.add (continuousOn_const.mul ((continuousOn_const.mul (hsc.mono hR2)).mul
    (h2.sub ((hgc i).mono hR2))))

/-- The gradient representative of a linear functional, in chart coordinates. -/
theorem section5_vd_face_c_facts (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (hh : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (D₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    let c := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D₀
    Q.symm (WithLp.toLp 2 ((Q c).fst, (Q c).snd)) = c ∧
    (Q c).snd = D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) ∧
    ∀ t, fderiv ℝ hh t (Q c).fst = D₀ (Q.symm (WithLp.toLp 2 (gradient hh t, (0 : ℝ)))) := by
  intro c
  have hcD : ∀ w, inner ℝ c w = D₀ w := fun w => InnerProductSpace.toDual_symm_apply
  refine ⟨?_, ?_, fun t => ?_⟩
  · have : WithLp.toLp 2 ((Q c).fst, (Q c).snd) = Q c := rfl
    rw [this, LinearIsometryEquiv.symm_apply_apply]
  · rw [← hcD, section5_vd_inner_e]; simp
  · rw [← hcD, section5_vd_inner_e, mul_zero, add_zero, real_inner_comm, ← inner_gradient_left]

end PaperFormalization.Internal
