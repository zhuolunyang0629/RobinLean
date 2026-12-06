module

public import PaperFormalization.Internal.GT836TraceChartStatement
public import PaperFormalization.Internal.GT836AbsorbFlux
public import PaperFormalization.Internal.H1SmoothDensity
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # Half-ball trace: Green's formula on the half ball `B₂ ∩ {x_j > 0}`

For ambient `C¹` compactly supported data supported in `B₂`: the normal part is the flat flux
identity (flux absorption), the tangential part vanishes (smooth cut-offs in `x_j` and dominated convergence).
Also: the flat part lies in the frontier, and the `H¹` components are `1`-Lipschitz. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836TraceChart

/-- Tangential integration by parts on the half space `{x_j > 0}`. -/
theorem halfSpace_integral_fderiv_tangential_eq_zero {n : ℕ} (j : Fin n) {F : E n → ℝ}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) {v : E n} (hv : v j = 0) :
    ∫ x in {x : E n | 0 < x j}, fderiv ℝ F x v = 0 := by
  let η : ℕ → E n → ℝ := fun k x => Real.smoothTransition (((k : ℝ) + 1) * x j)
  have hηd (k : ℕ) (x : E n) : HasFDerivAt (η k)
      (deriv Real.smoothTransition (((k : ℝ) + 1) * x j) •
        (((k : ℝ) + 1) • (EuclideanSpace.proj j : E n →L[ℝ] ℝ))) x := by
    have hlin : HasFDerivAt (fun y : E n => ((k : ℝ) + 1) * (EuclideanSpace.proj j : E n →L[ℝ] ℝ) y)
        (((k : ℝ) + 1) • (EuclideanSpace.proj j : E n →L[ℝ] ℝ)) x :=
      (EuclideanSpace.proj j : E n →L[ℝ] ℝ).hasFDerivAt.const_mul _
    have hst : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (((k : ℝ) + 1) * x j)) (((k : ℝ) + 1) * x j) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    exact hst.comp_hasFDerivAt x hlin
  have hη0 (k : ℕ) (x : E n) : fderiv ℝ (η k) x v = 0 := by
    rw [(hηd k x).fderiv]
    simp [hv]
  have hηc (k : ℕ) : Continuous (η k) :=
    Real.smoothTransition.continuous.comp (continuous_const.mul
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)))
  have hDc : Continuous fun x => fderiv ℝ F x v :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDs : HasCompactSupport fun x => fderiv ℝ F x v :=
    (hFc.fderiv ℝ).comp_left (g := fun L : E n →L[ℝ] ℝ => L v) (by simp)
  have hk (k : ℕ) : ∫ x, η k x * fderiv ℝ F x v = 0 := by
    have hfg' : Integrable (fun x => η k x * fderiv ℝ F x v) :=
      ((hηc k).mul hDc).integrable_of_hasCompactSupport (hDs.mul_left)
    have hfg : Integrable (fun x => η k x * F x) :=
      ((hηc k).mul hF.continuous).integrable_of_hasCompactSupport (hFc.mul_left)
    have hf'g : Integrable (fun x => fderiv ℝ (η k) x v * F x) :=
      (integrable_zero _ _ volume).congr (ae_of_all _ fun x => by
        simp only [hη0 k x, zero_mul, Pi.zero_apply])
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg
      (fun x _ => (hηd k x).differentiableAt)
      (fun x _ => (hF.differentiable one_ne_zero) x)]
    simp only [hη0, zero_mul, integral_zero, neg_zero]
  have hH : MeasurableSet {x : E n | 0 < x j} :=
    (isOpen_lt continuous_const ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))).measurableSet
  have hlim : Tendsto (fun k => ∫ x, η k x * fderiv ℝ F x v) atTop
      (𝓝 (∫ x, {x : E n | 0 < x j}.indicator (fun x => fderiv ℝ F x v) x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖fderiv ℝ F x v‖)
      (fun k => ((hηc k).mul hDc).aestronglyMeasurable)
      (hDc.norm.integrable_of_hasCompactSupport hDs.norm) (fun k => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · rw [norm_mul]
      have h1 : ‖η k x‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      calc ‖η k x‖ * ‖fderiv ℝ F x v‖ ≤ 1 * ‖fderiv ℝ F x v‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = ‖fderiv ℝ F x v‖ := one_mul _
    · by_cases hx : 0 < x j
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / x j)
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop N] with k hk
        have hk1 : 1 ≤ ((k : ℝ) + 1) * x j := by
          have h1 : (1 / x j) * x j = 1 := by field_simp
          have h2 : (N : ℝ) ≤ k := by exact_mod_cast hk
          have h3 : 1 / x j * x j < (N : ℝ) * x j := mul_lt_mul_of_pos_right hN hx
          have h4 : (N : ℝ) * x j ≤ ((k : ℝ) + 1) * x j :=
            mul_le_mul_of_nonneg_right (by linarith) hx.le
          linarith
        simp only [η, Real.smoothTransition.one_of_one_le hk1, one_mul,
          Set.indicator_of_mem (show x ∈ {x : E n | 0 < x j} from hx)]
      · apply tendsto_const_nhds.congr'
        filter_upwards with k
        have hk0 : ((k : ℝ) + 1) * x j ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hx)
        simp only [η, Real.smoothTransition.zero_of_nonpos hk0, zero_mul,
          Set.indicator_of_notMem (show x ∉ {x : E n | 0 < x j} from hx)]
  rw [integral_indicator hH] at hlim
  simp only [hk] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Green's formula on the half ball for an ambient `C¹` function supported in the ball. -/
theorem halfBall_integral_fderiv {n : ℕ} (j : Fin n) {F : E n → ℝ}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F)
    (hFB : tsupport F ⊆ Metric.ball (0 : E n) 2) (v : E n) :
    ∫ x in {x ∈ Metric.ball (0 : E n) 2 | 0 < x j}, fderiv ℝ F x v =
      -(v j * ∫ x, F x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
        {x ∈ Metric.ball (0 : E n) 2 | x j = 0}) := by
  set e : E n := PiLp.single 2 j (1 : ℝ) with he
  set v' : E n := v - v j • e with hv'
  have hej : e j = 1 := by simp [he]
  have hv'j : v' j = 0 := by simp [hv', hej]
  have hDc (w : E n) : Continuous fun x => fderiv ℝ F x w :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDs (w : E n) : HasCompactSupport fun x => fderiv ℝ F x w :=
    (hFc.fderiv ℝ).comp_left (g := fun L : E n →L[ℝ] ℝ => L w) (by simp)
  have hInt (w : E n) : Integrable (fun x => fderiv ℝ F x w) :=
    (hDc w).integrable_of_hasCompactSupport (hDs w)
  have hsplit (x : E n) : fderiv ℝ F x v = v j * fderiv ℝ F x e + fderiv ℝ F x v' := by
    have : v = v j • e + v' := by simp [hv']
    conv_lhs => rw [this]
    rw [map_add, map_smul, smul_eq_mul]
  have hflux := gt836V05b_flux_identity j (r := 2) two_pos (q := fun _ => (1 : ℝ))
    continuousOn_const hF hFc hFB
  simp only [one_mul, neg_mul] at hflux
  have hW_eq : ∫ x in {x ∈ Metric.ball (0 : E n) 2 | 0 < x j}, fderiv ℝ F x v' =
      ∫ x in {x : E n | 0 < x j}, fderiv ℝ F x v' := by
    have hcj : Continuous fun x : E n => x j := (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
    have h := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun x => fderiv ℝ F x v') (s := {x ∈ Metric.ball (0 : E n) 2 | 0 < x j})
      (t := {x : E n | 0 < x j}) (isOpen_lt continuous_const hcj).measurableSet
      (fun x hx => hx.2) (fun x hx => by
        have hxs : x ∉ tsupport F := fun h => hx.2 ⟨hFB h, hx.1⟩
        rw [fderiv_of_notMem_tsupport ℝ hxs]
        rfl)
    exact h.symm
  rw [MeasureTheory.integral_congr_ae (ae_of_all _ hsplit)]
  rw [integral_add ((hInt e).integrableOn.const_mul _) (hInt v').integrableOn, integral_const_mul,
    hW_eq, halfSpace_integral_fderiv_tangential_eq_zero j hF hFc hv'j, add_zero, hflux,
    integral_neg, mul_neg, neg_neg]


/-- Real arithmetic: `a² = b² + c²` with `a, b ≥ 0` gives `b ≤ a`. -/
theorem le_of_sq_eq_add {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2 + c ^ 2) :
    b ≤ a := by
  nlinarith [sq_nonneg c]

open PaperFormalization.Sobolev in
/-- The `H¹` components are `1`-Lipschitz. -/
theorem dist_comp_le {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v u : h1_subspace Ω) :
    dist v.val.fst u.val.fst ≤ dist v u ∧ dist v.val.snd u.val.snd ≤ dist v u := by
  have h := dist_sq_h1_subspace_components v u
  exact ⟨le_of_sq_eq_add dist_nonneg dist_nonneg h,
    le_of_sq_eq_add dist_nonneg dist_nonneg (h.trans (add_comm _ _))⟩

/-- The flat part of the half ball lies in its frontier. -/
theorem halfBall_flat_subset_frontier {n : ℕ} (j : Fin n) {W : Set (E n)}
    (hW : W = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j}) :
    {x ∈ Metric.ball (0 : E n) 2 | x j = 0} ⊆ frontier W := by
  intro x hx
  have hcj : Continuous fun x : E n => x j := (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
  have hWo : IsOpen W := by
    rw [hW]
    exact Metric.isOpen_ball.inter (isOpen_lt continuous_const hcj)
  rw [hWo.frontier_eq]
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε => ?_, fun h => ?_⟩
  · have hx2 : ‖x‖ < 2 := by simpa using hx.1
    set δ : ℝ := min (ε / 2) ((2 - ‖x‖) / 2) with hδ
    have hδpos : 0 < δ := lt_min (half_pos hε) (by linarith)
    set e : E n := PiLp.single 2 j (1 : ℝ)
    have hen : ‖e‖ = 1 := by simp [e]
    refine ⟨x + δ • e, ?_, ?_⟩
    · rw [hW]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        calc ‖x + δ • e‖ ≤ ‖x‖ + ‖δ • e‖ := norm_add_le _ _
          _ = ‖x‖ + δ := by rw [norm_smul, hen, mul_one, Real.norm_eq_abs, abs_of_pos hδpos]
          _ < 2 := by have := min_le_right (ε / 2) ((2 - ‖x‖) / 2); linarith
      · simp [e, hx.2, hδpos]
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hen, mul_one,
        Real.norm_eq_abs, abs_of_pos hδpos]
      have := min_le_left (ε / 2) ((2 - ‖x‖) / 2)
      linarith
  · rw [hW] at h
    exact (lt_irrefl (0 : ℝ)) (hx.2 ▸ h.2)

/-- Green's formula on the half ball for a product of `C¹` compactly supported functions. -/
theorem halfBall_green_smooth {n : ℕ} (j : Fin n) {ψ φ : E n → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψB : tsupport ψ ⊆ Metric.ball (0 : E n) 2)
    (hφ1 : ContDiff ℝ 1 φ) (v : E n) :
    (∫ x in {x ∈ Metric.ball (0 : E n) 2 | 0 < x j}, ψ x * inner ℝ v (gradient φ x)) +
      ∫ x in {x ∈ Metric.ball (0 : E n) 2 | 0 < x j}, fderiv ℝ ψ x v * φ x =
      -(v j * ∫ x, ψ x * φ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
        {x ∈ Metric.ball (0 : E n) 2 | x j = 0}) := by
  have hF : ContDiff ℝ 1 (fun x => ψ x * φ x) := hψ.mul hφ1
  have hFc : HasCompactSupport (fun x => ψ x * φ x) := hψc.mul_right
  have hFB : tsupport (fun x => ψ x * φ x) ⊆ Metric.ball (0 : E n) 2 :=
    (tsupport_mul_subset_left).trans hψB
  have hG := halfBall_integral_fderiv j hF hFc hFB v
  have hdF (x : E n) : fderiv ℝ (fun x => ψ x * φ x) x v =
      ψ x * inner ℝ v (gradient φ x) + fderiv ℝ ψ x v * φ x := by
    rw [fderiv_fun_mul ((hψ.differentiable one_ne_zero) x) ((hφ1.differentiable one_ne_zero) x)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [real_inner_comm, inner_gradient_left]
    ring
  simp only [hdF] at hG
  have hDψc : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDψs : HasCompactSupport fun x => fderiv ℝ ψ x v :=
    (hψc.fderiv ℝ).comp_left (g := fun L : E n →L[ℝ] ℝ => L v) (by simp)
  have hI1 : Integrable (fun x => ψ x * inner ℝ v (gradient φ x))
      (volume.restrict {x ∈ Metric.ball (0 : E n) 2 | 0 < x j}) :=
    ((hψ.continuous.mul (continuous_const.inner
      ((InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp
        (hφ1.continuous_fderiv one_ne_zero)))).integrable_of_hasCompactSupport
        hψc.mul_right).integrableOn
  have hI2 : Integrable (fun x => fderiv ℝ ψ x v * φ x)
      (volume.restrict {x ∈ Metric.ball (0 : E n) 2 | 0 < x j}) :=
    ((hDψc.mul hφ1.continuous).integrable_of_hasCompactSupport hDψs.mul_right).integrableOn
  rw [integral_add hI1 hI2] at hG
  exact hG

end PaperFormalization.Internal.GT836TraceChart

end
