module

public import PaperFormalization.Internal.Section7MainProjStatements2
public import PaperFormalization.Internal.Section7MainProjComposeAux
public import PaperFormalization.Internal.Section7MainProjPolar
public import PaperFormalization.Internal.Section7MainProjSphere
public import PaperFormalization.Internal.Section7MainProjTest
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.ByContra

/-! # The first-mode projection part 2: regularity of the first modes

Continuity of `W(r) = ∫ V(rξ)ξ₁ dP` on `(−1,1)` by dominated convergence (V bounded on compact balls
`|t| ≤ (1+|r₀|)/2`), and measurability of the modes of strongly measurable fields (`integral_prod_right'`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section7_proj_sphere_aesm (n : ℕ) (hn : 2 ≤ n) (V : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hVc : ContinuousOn V (Metric.ball 0 1)) (r : ℝ) (hr : |r| < 1) :
    AEStronglyMeasurable (fun ξ => V (r • ξ)) (t7pP n hn) := by
  have hnorm : ∀ᵐ θ ∂(t7pP n hn), ‖θ‖ = 1 := section7_proj_sphere_ae_norm (n - 1) (by omega)
  let U : Set (EuclideanSpace ℝ (Fin (n - 1))) := {ξ | ‖r • ξ‖ < 1}
  have hUo : IsOpen U := isOpen_lt (continuous_norm.comp (continuous_const_smul r)) continuous_const
  have hcont : ContinuousOn (fun ξ => V (r • ξ)) U := by
    refine hVc.comp (continuous_const_smul r).continuousOn ?_
    intro ξ hξ
    exact mem_ball_zero_iff.mpr hξ
  have hU : ∀ᵐ ξ ∂(t7pP n hn), ξ ∈ U := by
    filter_upwards [hnorm] with ξ hξ
    change ‖r • ξ‖ < 1
    rw [norm_smul, hξ, mul_one, Real.norm_eq_abs]
    exact hr
  have h := hcont.aestronglyMeasurable (μ := t7pP n hn) hUo.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem hU] at h

theorem section7_proj_mode_continuous (n : ℕ) (hn : 2 ≤ n) (V : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hVc : ContinuousOn V (Metric.ball 0 1)) (r₀ : ℝ) (hr₀ : |r₀| < 1) :
    ContinuousAt (t7p_mode n hn V) r₀ := by
  have := section7_proj_isProb n hn
  have hnorm : ∀ᵐ θ ∂(t7pP n hn), ‖θ‖ = 1 := section7_proj_sphere_ae_norm (n - 1) (by omega)
  set ρ₁ := (1 + |r₀|) / 2 with hρ₁
  have hρ₁1 : ρ₁ < 1 := by rw [hρ₁]; linarith
  have hρ₁r : |r₀| < ρ₁ := by rw [hρ₁]; linarith
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) ρ₁ ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball hρ₁1
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) ρ₁).exists_bound_of_continuousOn
    (hVc.mono hsub)
  have hnear : ∀ᶠ r in 𝓝 r₀, |r| < ρ₁ :=
    (continuous_abs.tendsto r₀).eventually (Iio_mem_nhds hρ₁r)
  have hmeas : ∀ᶠ r in 𝓝 r₀, AEStronglyMeasurable (fun ξ => V (r • ξ) * ξ (t7j1 n hn)) (t7pP n hn) := by
    filter_upwards [hnear] with r hr
    exact (section7_proj_sphere_aesm n hn V hVc r (hr.trans hρ₁1)).mul
      (section7_proj_coord_contDiff _).continuous.aestronglyMeasurable
  have hbound : ∀ᶠ r in 𝓝 r₀, ∀ᵐ ξ ∂(t7pP n hn), ‖V (r • ξ) * ξ (t7j1 n hn)‖ ≤ M := by
    filter_upwards [hnear] with r hr
    filter_upwards [hnorm] with ξ hξ
    have hmem : r • ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) ρ₁ := by
      rw [mem_closedBall_zero_iff, norm_smul, hξ, mul_one, Real.norm_eq_abs]
      exact hr.le
    have h1 := hM _ hmem
    have h2 := section7_proj_coord_abs_le (t7j1 n hn) ξ
    rw [hξ] at h2
    rw [norm_mul, Real.norm_eq_abs (ξ _)]
    have h0 : 0 ≤ ‖V (r • ξ)‖ := norm_nonneg _
    calc ‖V (r • ξ)‖ * |ξ (t7j1 n hn)| ≤ ‖V (r • ξ)‖ * 1 := mul_le_mul_of_nonneg_left h2 h0
      _ ≤ M := by linarith
  have hcont : ∀ᵐ ξ ∂(t7pP n hn), ContinuousAt (fun r => V (r • ξ) * ξ (t7j1 n hn)) r₀ := by
    filter_upwards [hnorm] with ξ hξ
    have hin : r₀ • ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 := by
      rw [mem_ball_zero_iff, norm_smul, hξ, mul_one, Real.norm_eq_abs]
      exact hr₀
    have hV : ContinuousAt V (r₀ • ξ) := hVc.continuousAt (Metric.isOpen_ball.mem_nhds hin)
    have hs : ContinuousAt (fun r : ℝ => r • ξ) r₀ := (continuous_id.smul continuous_const).continuousAt
    have h1 : ContinuousAt (fun r : ℝ => V (r • ξ)) r₀ :=
      ContinuousAt.comp (g := V) (f := fun r : ℝ => r • ξ) hV hs
    exact h1.mul continuousAt_const
  exact continuousAt_of_dominated hmeas hbound (integrable_const M) hcont

theorem section7_proj_mode_measurable (n : ℕ) (hn : 2 ≤ n)
    (f : ℝ × EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hf : Measurable f) :
    AEStronglyMeasurable (fun r => ∫ ξ, f (r, ξ) ∂(t7pP n hn)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have := section7_proj_isProb n hn
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := t7pP n hn)).aestronglyMeasurable

theorem section7_proj_regularity : t7_proj_mode_regularity_statement := by
  intro n hn
  have hcm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin (n - 1)) => p.2 (t7j1 n hn)) :=
    (section7_proj_coord_contDiff _).continuous.measurable.comp measurable_snd
  have hsm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin (n - 1)) => p.1 • p.2) :=
    (continuous_fst.smul continuous_snd).measurable
  refine ⟨fun V hVc => ⟨?_, fun r hr => section7_proj_sphere_aesm n hn V hVc r ?_⟩,
    fun F hF => ⟨?_, ?_⟩, fun G hG => ?_⟩
  · intro r hr
    have hr' : |r| < 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
    exact (section7_proj_mode_continuous n hn V hVc r hr').continuousWithinAt
  · rw [abs_of_pos hr.1]
    exact hr.2
  · exact section7_proj_mode_measurable n hn _
      ((Measurable.inner measurable_snd (hF.measurable.comp hsm)).mul hcm)
  · exact section7_proj_mode_measurable n hn _
      ((section7_proj_coord_contDiff _).continuous.measurable.comp (hF.measurable.comp hsm))
  · exact section7_proj_mode_measurable n hn _ ((hG.measurable.comp hsm).mul hcm)

end PaperFormalization.Internal

end
