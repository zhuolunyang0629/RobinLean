module

public import PaperFormalization.Internal.Section5SphericalMeanCalculusDeriv

set_option autoImplicit false

@[expose] public section


open MeasureTheory Filter Metric Set
open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section5_spherical_mean_second_hasDerivAt
    (d : ℕ) (hd : 1 ≤ d) (R : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hv : ContDiffOn ℝ 2 v (ball 0 R))
    (r : ℝ) (hr : r ∈ Ioo (-R) R) :
    HasDerivAt
      (fun t => average (section5SphereProbability d hd 1 zero_lt_one)
        (fun θ => fderiv ℝ v (t • θ) θ))
      (average (section5SphereProbability d hd 1 zero_lt_one)
        (fun θ => fderiv ℝ (fderiv ℝ v) (r • θ) θ θ)) r := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set E := Metric.sphere 0 1
  let H : Measure E := Measure.euclideanHausdorffMeasure (d - 1)
  let ν : Measure E := section5SphereProbability d hd 1 zero_lt_one
  let F : ℝ → E → ℝ := fun t θ => fderiv ℝ v (t • θ) θ
  let F' : ℝ → E → ℝ := fun t θ => fderiv ℝ (fderiv ℝ v) (t • θ) θ θ
  haveI : IsProbabilityMeasure ν := ⟨(section5_sphere_mass d hd 1 zero_lt_one).2.2⟩
  have hν : ν = (H S)⁻¹ • H.restrict S := by rfl
  have hunit : ∀ᵐ θ ∂ν, ‖θ‖ = 1 := by
    rw [hν]
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with θ hθ
    exact mem_sphere_zero_iff_norm.mp hθ
  have hrabs : |r| < R := abs_lt.mpr ⟨hr.1, hr.2⟩
  let a : ℝ := (|r| + R) / 2
  have hra : |r| < a := by dsimp [a]; linarith
  have haR : a < R := by dsimp [a]; linarith
  let δ : ℝ := (a - |r|) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hrad (t : ℝ) (ht : t ∈ ball r δ) (θ : E) (hθ : ‖θ‖ = 1) : ‖t • θ‖ < a := by
    have htr : |t-r| < δ := by simpa only [dist_eq_norm, Real.norm_eq_abs] using (mem_ball.mp ht)
    have htabs : |t| < a := by
      calc
        |t| = |(t-r)+r| := by congr 1; ring
        _ ≤ |t-r| + |r| := abs_add_le _ _
        _ < δ + |r| := by linarith
        _ < a := by dsimp [δ]; linarith
    rw [norm_smul, Real.norm_eq_abs, hθ, mul_one]
    exact htabs
  have hball (t : ℝ) (ht : t ∈ ball r δ) (θ : E) (hθ : ‖θ‖ = 1) : t • θ ∈ ball (0:E) R := by
    apply mem_ball_zero_iff.mpr
    exact (hrad t ht θ hθ).trans haR
  have hD1 : ContinuousOn (fderiv ℝ v) (ball (0:E) R) :=
    hv.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num : (1:ℕ∞ω) ≤ 2)
  have hD2cont : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (ball (0:E) R) := by
    have hD1diff : ContDiffOn ℝ 1 (fderiv ℝ v) (ball (0:E) R) :=
      hv.fderiv_of_isOpen isOpen_ball (by norm_num : (1:ℕ∞ω) + 1 ≤ 2)
    exact hD1diff.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num : (1:ℕ∞ω) ≤ 1)
  have hFcont (t : ℝ) (ht : t ∈ ball r δ) : ContinuousOn (F t) S := by
    dsimp [F]
    exact (hD1.comp (continuous_const_smul t).continuousOn (fun θ hθ =>
      hball t ht θ (mem_sphere_zero_iff_norm.mp hθ))).clm_apply continuousOn_id
  have hFmeas (t : ℝ) (ht : t ∈ ball r δ) : AEStronglyMeasurable (F t) ν := by
    rw [hν]
    exact (hFcont t ht).aestronglyMeasurable_of_isCompact
      (isCompact_sphere (0:E) 1) isClosed_sphere.measurableSet |>.smul_measure _
  have hF'cont (t : ℝ) (ht : t ∈ ball r δ) : ContinuousOn (F' t) S := by
    dsimp [F']
    exact ((hD2cont.comp (continuous_const_smul t).continuousOn (fun θ hθ =>
      hball t ht θ (mem_sphere_zero_iff_norm.mp hθ))).clm_apply continuousOn_id).clm_apply continuousOn_id
  have hF'meas (t : ℝ) (ht : t ∈ ball r δ) : AEStronglyMeasurable (F' t) ν := by
    rw [hν]
    exact (hF'cont t ht).aestronglyMeasurable_of_isCompact
      (isCompact_sphere (0:E) 1) isClosed_sphere.measurableSet |>.smul_measure _
  have hn : S.Nonempty := by
    let e : E := PiLp.single 2 ⟨0, hd⟩ (1:ℝ)
    have he : ‖e‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e, Real.sqrt_sq_eq_abs]
    exact ⟨e, mem_sphere_zero_iff_norm.mpr he⟩
  obtain ⟨θ₀,hθ₀,hmax⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn hn
    (hFcont r (mem_ball_self hδ)).norm
  have hFint : Integrable (F r) ν := by
    apply Integrable.of_bound (hFmeas r (mem_ball_self hδ)) ‖F r θ₀‖
    filter_upwards [hunit] with θ hθ
    exact hmax (mem_sphere_zero_iff_norm.mpr hθ)
  have hD2closed : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (closedBall 0 a) :=
    hD2cont.mono (by
      intro x hx
      exact mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hx) haR))
  let P : Set (E × E) := closedBall 0 a ×ˢ S
  have hD2prod : ContinuousOn (fun p : E × E => fderiv ℝ (fderiv ℝ v) p.1) P := by
    exact hD2closed.comp continuous_fst.continuousOn (by intro p hp; exact hp.1)
  have hD2prod1 : ContinuousOn
      (fun p : E × E => fderiv ℝ (fderiv ℝ v) p.1 p.2) P :=
    hD2prod.clm_apply continuous_snd.continuousOn
  have hWcont : ContinuousOn
      (fun p : E × E => fderiv ℝ (fderiv ℝ v) p.1 p.2 p.2) P :=
    hD2prod1.clm_apply continuous_snd.continuousOn
  have hWnorm : ContinuousOn
      (fun p : E × E => ‖fderiv ℝ (fderiv ℝ v) p.1 p.2 p.2‖) P := hWcont.norm
  have hPcompact : IsCompact P := by
    dsimp [P]
    exact (isCompact_closedBall (0:E) a).prod (isCompact_sphere (0:E) 1)
  have ha0 : 0 < a := (abs_nonneg r).trans_lt hra
  have h0ball : (0:E) ∈ closedBall 0 a := mem_closedBall_zero_iff.mpr (by simpa using ha0.le)
  have hPne : P.Nonempty := ⟨(0, θ₀), ⟨h0ball, hθ₀⟩⟩
  obtain ⟨p₀,hp₀,hmaxD2⟩ := hPcompact.exists_isMaxOn hPne hWnorm
  let M : ℝ := ‖fderiv ℝ (fderiv ℝ v) p₀.1 p₀.2 p₀.2‖
  have hbound (t : ℝ) (ht : t ∈ ball r δ) (θ : E) (hθ : ‖θ‖ = 1) : ‖F' t θ‖ ≤ M := by
    have hpair : (t • θ, θ) ∈ P :=
      ⟨mem_closedBall_zero_iff.mpr (hrad t ht θ hθ).le, mem_sphere_zero_iff_norm.mpr hθ⟩
    simpa [F', M] using hmaxD2 hpair
  have hdiff (θ : E) (hθ : ‖θ‖ = 1) (t : ℝ) (ht : t ∈ ball r δ) :
      HasDerivAt (F · θ) (F' t θ) t := by
    have htv := hball t ht θ hθ
    have hD1diff : ContDiffOn ℝ 1 (fderiv ℝ v) (ball (0:E) R) :=
      hv.fderiv_of_isOpen isOpen_ball (by norm_num : (1:ℕ∞ω) + 1 ≤ 2)
    have hAt : DifferentiableAt ℝ (fderiv ℝ v) (t • θ) :=
      (hD1diff.differentiableOn (by norm_num)) (t • θ) htv |>.differentiableAt
        (isOpen_ball.mem_nhds htv)
    have hDv : HasFDerivAt (fderiv ℝ v)
        (fderiv ℝ (fderiv ℝ v) (t • θ)) (t • θ) := hAt.hasFDerivAt
    have hEval : HasFDerivAt (fun x:E => fderiv ℝ v x θ)
        ((fderiv ℝ (fderiv ℝ v) (t • θ)).flip θ) (t • θ) := by
      have h := hDv.clm_apply (hasFDerivAt_const θ (t • θ))
      simpa using h
    have hlin : HasFDerivAt (fun s : ℝ => s • θ)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight θ) t := (hasFDerivAt_id t).smul_const θ
    have hcomp := hEval.comp t hlin
    have hcomp' := hcomp.hasDerivAt
    change HasDerivAt (fun s : ℝ => fderiv ℝ v (s • θ) θ) _ t at hcomp'
    simpa [F, F', Function.comp_def, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRight_apply] using hcomp'
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (F := F) (x₀ := r) (s := ball r δ) (bound := fun _ : E => M)
    (ball_mem_nhds r hδ)
    (by filter_upwards [ball_mem_nhds r hδ] with t ht; exact hFmeas t ht)
    hFint
    (hF'meas r (mem_ball_self hδ))
    (by filter_upwards [hunit] with θ hθ t ht; exact hbound t ht θ hθ)
    (by simp)
    (by filter_upwards [hunit] with θ hθ t ht; exact hdiff θ hθ t ht)
  have hG : HasDerivAt (fun t => ∫ θ, F t θ ∂ν) (∫ θ, F' r θ ∂ν) r := hmain.2
  have hV : (fun t => average ν (F t)) = fun t => ∫ θ, F t θ ∂ν := by
    funext t
    simpa using (average_eq_integral (μ := ν) (f := F t))
  have hresult : HasDerivAt (fun t => average ν (F t)) (average ν (F' r)) r := by
    have h := hG.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hV)
    convert h using 1
    change average ν (F' r) = ∫ θ, F' r θ ∂ν
    exact average_eq_integral (μ := ν) (f := F' r)
  simpa [F, ν] using hresult

end PaperFormalization.Internal
