module

public import PaperFormalization.Internal.GT836HalfBallTraceDilation
public import PaperFormalization.Internal.WeakGradientComp
public import PaperFormalization.Internal.CompactSmoothCutoff
public import PaperFormalization.Internal.H1InteriorCutoff
public import PaperFormalization.Internal.H1SmoothApproximation
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import PaperFormalization.Internal.WeakGradientBasic

/-! # V09b: smooth approximants vanishing near the flat part

The contracted zero extension is `H¹` on a neighbourhood of the closed half ball; after a cut-off it is
`H¹` on the whole space and its mollifications converge, vanish near `T*`, and approximate the
contracted function and its gradient on the half ball. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836TraceChart

open PaperFormalization.Sobolev in
/-- Weak gradient of the contracted function on the preimage of the ball. -/
theorem dil_weak_gradient {n : ℕ} {e : E n} {f : E n → ℝ} {g : E n → E n}
    (hfg : has_weak_gradient_on (⟨Metric.ball (0 : E n) 2, Metric.isOpen_ball⟩ : O n) f g)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    has_weak_gradient_on (⟨dil e t ⁻¹' Metric.ball (0 : E n) 2,
        Metric.isOpen_ball.preimage (continuous_dil e t)⟩ : O n)
      (fun x => f (dil e t x)) (fun x => (1 - t) • g (dil e t x)) := by
  have h1t : 0 < 1 - t := by linarith
  set X : E n → E n := dil e t with hX
  set Xinv : E n → E n := fun y => (1 - t)⁻¹ • (y + t • e) with hXinv
  have hXc : ContDiff ℝ 1 X := contDiff_dil e t
  have hXinvc : ContDiff ℝ 1 Xinv := by simp only [hXinv]; fun_prop
  have hXd (y : E n) : HasFDerivAt X ((1 - t) • ContinuousLinearMap.id ℝ (E n)) y :=
    ((hasFDerivAt_id y).const_smul (1 - t)).sub_const (t • e)
  have hXinvd (y : E n) : HasFDerivAt Xinv ((1 - t)⁻¹ • ContinuousLinearMap.id ℝ (E n)) y := by
    simp only [hXinv]
    exact ((hasFDerivAt_id y).add_const (t • e)).const_smul (1 - t)⁻¹
  let B : O n := ⟨Metric.ball (0 : E n) 2, Metric.isOpen_ball⟩
  let Y : O n := ⟨X ⁻¹' Metric.ball (0 : E n) 2, Metric.isOpen_ball.preimage (continuous_dil e t)⟩
  have hleft (y : E n) : Xinv (X y) = y := by
    simp only [hX, hXinv, dil, sub_add_cancel, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul]
  have hright (y : E n) : X (Xinv y) = y := by
    simp only [hX, hXinv, dil, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul, add_sub_cancel_right]
  have hnormX (y : E n) : ‖fderiv ℝ X y‖ ≤ 2 := by
    rw [(hXd y).fderiv]
    refine (norm_smul_le (1 - t) (ContinuousLinearMap.id ℝ (E n))).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos h1t]
    calc (1 - t) * ‖ContinuousLinearMap.id ℝ (E n)‖ ≤ 1 * 1 :=
          mul_le_mul (by linarith) ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
      _ ≤ 2 := by norm_num
  have hnormXinv (y : E n) : ‖fderiv ℝ Xinv y‖ ≤ 2 := by
    rw [(hXinvd y).fderiv]
    refine (norm_smul_le ((1 - t)⁻¹) (ContinuousLinearMap.id ℝ (E n))).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1t)]
    have : (1 - t)⁻¹ ≤ 2 := by rw [inv_le_comm₀ h1t two_pos]; linarith
    calc (1 - t)⁻¹ * ‖ContinuousLinearMap.id ℝ (E n)‖ ≤ 2 * 1 :=
          mul_le_mul this ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_two
      _ = 2 := mul_one 2
  have hcomp := has_weak_gradient_on_comp_diffeo B Y X Xinv (fun y hy => hy)
    (fun y hy => by change X (Xinv y) ∈ Metric.ball (0 : E n) 2; rw [hright]; exact hy)
    (fun y _ => hleft y) (fun y _ => hright y) hXc.contDiffOn hXinvc.contDiffOn 2
    (fun y _ => hnormX y) (fun y _ => hnormXinv y) f g (hf.restrict _) (hg.restrict _) hfg
  have hadj (y : E n) : (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (g (X y)) =
      (1 - t) • g (X y) := by
    rw [(hXd y).fderiv, map_smulₛₗ, ContinuousLinearMap.adjoint_id]
    simp
  simp only [hadj] at hcomp
  exact hcomp.2.2

open PaperFormalization.Sobolev in
/-- One mollified approximant of the contracted zero extension, vanishing near the flat part. -/
theorem halfBall_smooth_approx_fixed {n : ℕ} (j : Fin n) {W : O n}
    (hW : (W : Set (E n)) = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j})
    {e : E n} (hej : e j = 1) (hen : ‖e‖ = 1)
    {f : E n → ℝ} {g : E n → E n}
    (hfW : ∀ x, x j ≤ 0 → f x = 0)
    (hfg : has_weak_gradient_on (⟨Metric.ball (0 : E n) 2, Metric.isOpen_ball⟩ : O n) f g)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E n → ℝ, ContDiff ℝ ∞ v ∧ MemLp v 2 volume ∧ MemLp (gradient v) 2 volume ∧
      (∀ x : E n, x j < t / 2 → v x = 0) ∧
      (eLpNorm (fun x => v x - f (dil e t x)) 2 (volume.restrict (W : Set (E n)))).toReal < ε ∧
      (eLpNorm (fun x => gradient v x - (1 - t) • g (dil e t x)) 2
        (volume.restrict (W : Set (E n)))).toReal < ε := by
  classical
  have h1t : 0 < 1 - t := by linarith
  have hYw := dil_weak_gradient (e := e) hfg hf hg ht0 ht
  set X : E n → E n := dil e t with hX
  have hXc : ContDiff ℝ 1 X := contDiff_dil e t
  let Y : O n := ⟨X ⁻¹' Metric.ball (0 : E n) 2, Metric.isOpen_ball.preimage (continuous_dil e t)⟩
  -- the closure of `W` sits inside `Y`
  have hclW : closure (W : Set (E n)) ⊆ Metric.closedBall (0 : E n) 2 := by
    apply closure_minimal _ Metric.isClosed_closedBall
    rw [hW]
    exact fun x hx => Metric.ball_subset_closedBall hx.1
  have hclY : closure (W : Set (E n)) ⊆ (Y : Set (E n)) := by
    intro x hx
    have hx2 : ‖x‖ ≤ 2 := by simpa using hclW hx
    change X x ∈ Metric.ball (0 : E n) 2
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖X x‖ ≤ ‖(1 - t) • x‖ + ‖t • e‖ := norm_sub_le _ _
      _ = (1 - t) * ‖x‖ + t := by
          rw [norm_smul, norm_smul, hen, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h1t,
            abs_of_pos ht0, mul_one]
      _ ≤ (1 - t) * 2 + t := by linarith [mul_le_mul_of_nonneg_left hx2 h1t.le]
      _ < 2 := by linarith
  have hWbd : Bornology.IsBounded (W : Set (E n)) := by
    rw [hW]; exact Metric.isBounded_ball.subset (fun x hx => hx.1)
  obtain ⟨χ, hχ, hcχ, hsχ, hχone, -, hχgrad⟩ :=
    exists_contDiff_compact_cutoff_of_isCompact (U := Y) hWbd.isCompact_closure hclY
  let P : E n → ℝ := fun x => χ x * f (X x)
  let Q : E n → E n := fun x => χ x • ((1 - t) • g (X x)) + f (X x) • gradient χ x
  have hPQ : has_weak_gradient_on (⊤ : O n) P Q :=
    has_weak_gradient_on_univ_mul_contDiff_of_tsupport_subset hYw hχ hcχ hsχ
  have hmap : Measure.map X volume ≤ (((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) • (volume : Measure (E n)) :=
    map_dil_le e ht0.le ht
  have hfX : MemLp (fun x => f (X x)) 2 volume :=
    memLp_two_comp_of_map_le hXc.continuous.aemeasurable hmap hf
  have hgX : MemLp (fun x => g (X x)) 2 volume :=
    memLp_two_comp_of_map_le hXc.continuous.aemeasurable hmap hg
  have hgradχ_cont : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp
      ((hχ.of_le (by simp) : ContDiff ℝ 1 χ).continuous_fderiv one_ne_zero)
  have hgradχ_c : HasCompactSupport (gradient χ) :=
    (hcχ.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ (E n)).symm)
  have hχtop : MemLp χ ⊤ volume := hχ.continuous.memLp_top_of_hasCompactSupport hcχ _
  have hgχtop : MemLp (gradient χ) ⊤ volume :=
    hgradχ_cont.memLp_top_of_hasCompactSupport hgradχ_c _
  have hP : MemLp P 2 volume := hχtop.mul hfX
  have hQ : MemLp Q 2 volume := (hχtop.smul (hgX.const_smul (1 - t))).add (hfX.smul hgχtop)
  have hug : has_weak_gradient_on (⊤ : O n) (hP.toLp P) (hQ.toLp Q) :=
    (has_weak_gradient_on_congr_ae (ae_restrict_of_ae hP.coeFn_toLp)
      (ae_restrict_of_ae hQ.coeFn_toLp)).mpr hPQ
  let φ : ℕ → ContDiffBump (0 : E n) := fun k =>
    { rIn := (1 / ((k : ℝ) + 1)) / 2
      rOut := 1 / ((k : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := half_lt_self (by positivity) }
  have hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hreg, hconv1, hconv2⟩ := smooth_convolution_weak_gradient_and_tendsto_l2
    (hP.toLp P) (hQ.toLp Q) hug φ hφ
  obtain ⟨i, hi1, hi2, hi3⟩ := ((hφ.eventually (gt_mem_nhds (half_pos ht0))).and
    ((hconv1.eventually (gt_mem_nhds hε)).and (hconv2.eventually (gt_mem_nhds hε)))).exists
  set v : E n → ℝ := fun x => ∫ y, (φ i).normed volume y * (hP.toLp P : E n → ℝ) (x - y) ∂volume
    with hv
  set G : E n → E n := fun x => ∫ y, (φ i).normed volume y • (hQ.toLp Q : E n → E n) (x - y) ∂volume
    with hG
  have hvs : ContDiff ℝ ∞ v := (hreg i).1
  have hvm : MemLp v 2 volume := (hreg i).2.1
  have hGm : MemLp G 2 volume := (hreg i).2.2.1
  have hvG : ∀ x, HasGradientAt v (G x) x := (hreg i).2.2.2.2
  have hgr : gradient v = G := funext fun x => (hvG x).gradient
  have hi2' : (eLpNorm (fun x => v x - (hP.toLp P : E n → ℝ) x) 2 volume).toReal < ε := hi2
  have hi3' : (eLpNorm (fun x => G x - (hQ.toLp Q : E n → E n) x) 2 volume).toReal < ε := hi3
  have hone (x : E n) (hx : x ∈ (W : Set (E n))) : χ x = 1 :=
    (hχone.filter_mono (nhds_le_nhdsSet (subset_closure hx))).self_of_nhds
  refine ⟨v, hvs, hvm, by rw [hgr]; exact hGm, ?_, ?_, ?_⟩
  · intro x hx
    have hPz : ∀ z : E n, z j < t → P z = 0 := by
      intro z hz
      have hXz : (X z) j ≤ 0 := by
        have h1 : (X z) j = (1 - t) * z j - t := by
          simp only [hX, dil, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hej, mul_one]
        rw [h1]
        nlinarith
      simp only [P, hfW _ hXz, mul_zero]
    have h1 : (fun y => (hP.toLp P : E n → ℝ) (x - y)) =ᵐ[volume] fun y => P (x - y) :=
      (Measure.measurePreserving_sub_left (volume : Measure (E n)) x).quasiMeasurePreserving.ae_eq_comp
        hP.coeFn_toLp
    have hae : (fun y => (φ i).normed volume y * (hP.toLp P : E n → ℝ) (x - y)) =ᵐ[volume]
        fun _ => (0 : ℝ) := by
      filter_upwards [h1] with y hy
      have hval : (φ i).normed volume y * P (x - y) = 0 := by
        by_cases hyb : y ∈ Metric.ball (0 : E n) (φ i).rOut
        · have hyj : |y j| < t / 2 := by
            have h2 := PiLp.norm_apply_le y j
            rw [Metric.mem_ball, dist_zero_right] at hyb
            rw [Real.norm_eq_abs] at h2
            linarith
          have h3 : (x - y) j < t := by
            rw [PiLp.sub_apply]
            linarith [(abs_lt.mp hyj).1]
          rw [hPz (x - y) h3, mul_zero]
        · have h4 : (φ i).normed volume y = 0 := by
            rw [← Function.notMem_support, ContDiffBump.support_normed_eq]
            exact hyb
          rw [h4, zero_mul]
      exact (congrArg (fun a => (φ i).normed volume y * a) hy).trans hval
    change ∫ y, (φ i).normed volume y * (hP.toLp P : E n → ℝ) (x - y) ∂volume = 0
    rw [integral_congr_ae hae, integral_zero]
  · have hWP : ∀ᵐ x ∂volume.restrict (W : Set (E n)), (hP.toLp P : E n → ℝ) x = f (X x) := by
      filter_upwards [ae_restrict_of_ae hP.coeFn_toLp, ae_restrict_mem W.isOpen.measurableSet]
        with x h1 hx
      exact h1.trans (by simp only [P, hone x hx, one_mul])
    refine lt_of_le_of_lt (ENNReal.toReal_mono (hvm.sub (Lp.memLp _)).eLpNorm_ne_top ?_) hi2'
    refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [hWP] with x hx
    exact congrArg (fun a => v x - a) hx.symm
  · have hWQ : ∀ᵐ x ∂volume.restrict (W : Set (E n)),
        (hQ.toLp Q : E n → E n) x = (1 - t) • g (X x) := by
      filter_upwards [ae_restrict_of_ae hQ.coeFn_toLp, ae_restrict_mem W.isOpen.measurableSet]
        with x h1 hx
      exact h1.trans (by simp only [Q, hone x hx, hχgrad x (subset_closure hx), one_smul,
        smul_zero, add_zero])
    rw [hgr]
    refine lt_of_le_of_lt (ENNReal.toReal_mono (hGm.sub (Lp.memLp _)).eLpNorm_ne_top ?_) hi3'
    refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [hWQ] with x hx
    exact congrArg (fun a => G x - a) hx.symm

end PaperFormalization.Internal.GT836TraceChart

end
