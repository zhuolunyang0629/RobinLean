module

public import PaperFormalization.Internal.Section5SphericalMeanCalculusDeriv
public import Mathlib.MeasureTheory.Integral.Average

set_option autoImplicit false

@[expose] public section


open MeasureTheory Filter Metric Set
open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section5_spherical_mean_second_continuousAt
    (d : ℕ) (hd : 1 ≤ d) (R : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hv : ContDiffOn ℝ 2 v (ball 0 R))
    (r : ℝ) (hr : r ∈ Ioo (-R) R) :
    ContinuousAt
      (fun t => average (section5SphereProbability d hd 1 zero_lt_one)
        (fun θ => fderiv ℝ (fderiv ℝ v) (t • θ) θ θ)) r := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set E := Metric.sphere 0 1
  let H : Measure E := Measure.euclideanHausdorffMeasure (d - 1)
  let ν : Measure E := section5SphereProbability d hd 1 zero_lt_one
  let G : ℝ → E → ℝ := fun t θ => fderiv ℝ (fderiv ℝ v) (t • θ) θ θ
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
  have hD1 : ContDiffOn ℝ 1 (fderiv ℝ v) (ball (0:E) R) :=
    hv.fderiv_of_isOpen isOpen_ball (by norm_num : (1:ℕ∞ω) + 1 ≤ 2)
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (ball (0:E) R) :=
    hD1.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num : (1:ℕ∞ω) ≤ 1)
  have hGcont (t : ℝ) (ht : t ∈ ball r δ) : ContinuousOn (G t) S := by
    dsimp [G]
    exact ((hD2.comp (continuous_const_smul t).continuousOn (fun θ hθ =>
      hball t ht θ (mem_sphere_zero_iff_norm.mp hθ))).clm_apply continuousOn_id).clm_apply continuousOn_id
  have hGmeas (t : ℝ) (ht : t ∈ ball r δ) : AEStronglyMeasurable (G t) ν := by
    rw [hν]
    exact (hGcont t ht).aestronglyMeasurable_of_isCompact
      (isCompact_sphere (0:E) 1) isClosed_sphere.measurableSet |>.smul_measure _
  have hD2closed : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (closedBall 0 a) :=
    hD2.mono (by
      intro x hx
      exact mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hx) haR))
  have hn : S.Nonempty := by
    let e : E := PiLp.single 2 ⟨0, hd⟩ (1 : ℝ)
    have he : ‖e‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      simp [e]
    exact ⟨e, mem_sphere_zero_iff_norm.mpr he⟩
  obtain ⟨θ₀,hθ₀⟩ := hn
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
  have hbound (t : ℝ) (ht : t ∈ ball r δ) (θ : E) (hθ : ‖θ‖ = 1) : ‖G t θ‖ ≤ M := by
    have hpair : (t • θ, θ) ∈ P :=
      ⟨mem_closedBall_zero_iff.mpr (hrad t ht θ hθ).le, mem_sphere_zero_iff_norm.mpr hθ⟩
    simpa [G, M] using hmaxD2 hpair
  have hcontAE : ∀ᵐ θ ∂ν, ContinuousAt (fun t => G t θ) r := by
    filter_upwards [hunit] with θ hθ
    have hrball : r • θ ∈ ball (0:E) R := hball r (mem_ball_self hδ) θ hθ
    have hD2At := hD2.continuousAt (isOpen_ball.mem_nhds hrball)
    have hpath : ContinuousAt (fun t : ℝ => t • θ) r :=
      continuousAt_id.smul continuousAt_const
    have hcomp : ContinuousAt (fun t : ℝ => fderiv ℝ (fderiv ℝ v) (t • θ)) r := by
      simpa [Function.comp_def] using
        (ContinuousAt.comp_of_eq (g := fun x : E => fderiv ℝ (fderiv ℝ v) x)
          (f := fun t : ℝ => t • θ) (y := r • θ) hD2At hpath (by simp))
    dsimp [G]
    exact (hcomp.clm_apply continuousAt_const).clm_apply continuousAt_const
  have hboundAE : ∀ᶠ t in 𝓝 r, ∀ᵐ θ ∂ν, ‖G t θ‖ ≤ M := by
    filter_upwards [ball_mem_nhds r hδ] with t ht
    filter_upwards [hunit] with θ hθ
    exact hbound t ht θ hθ
  have hmeasAE : ∀ᶠ t in 𝓝 r, AEStronglyMeasurable (G t) ν := by
    filter_upwards [ball_mem_nhds r hδ] with t ht
    exact hGmeas t ht
  have hboundInt : Integrable (fun _ : E => M) ν := integrable_const M
  have hI : ContinuousAt (fun t => ∫ θ, G t θ ∂ν) r :=
    continuousAt_of_dominated hmeasAE hboundAE hboundInt hcontAE
  have hV : (fun t => average ν (G t)) = fun t => ∫ θ, G t θ ∂ν := by
    funext t
    simpa using (average_eq_integral (μ := ν) (f := G t))
  exact hI.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hV)

theorem section5_spherical_mean_second_continuousOn
    (d : ℕ) (hd : 1 ≤ d) (R : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hv : ContDiffOn ℝ 2 v (ball 0 R)) :
    ContinuousOn
      (fun r => average (section5SphereProbability d hd 1 zero_lt_one)
        (fun θ => fderiv ℝ (fderiv ℝ v) (r • θ) θ θ)) (Ioo (-R) R) := by
  intro r hr
  exact (section5_spherical_mean_second_continuousAt d hd R v hv r hr).continuousWithinAt

end PaperFormalization.Internal
