module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # From smooth to C¹ compactly supported tests

A weak identity `∫ Dφ(W) + ∫ h φ = 0` on an open set `U`, valid for every C^∞
test with compact support in `U` and with `W`, `h` integrable on `U`, extends to
every C¹ test with compact support in `U`: normalized bump convolutions of the
test stay supported in a fixed thickening inside `U` and converge uniformly
together with their derivatives, so dominated convergence passes to the limit. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped Topology ContDiff Convolution ENNReal

namespace PaperFormalization.Internal

/-- Normalized bump convolutions converge uniformly on uniformly continuous functions. -/
theorem section5_a01_gt811_tendstoUniformly_bump_convolution
    {d : ℕ} {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : UniformContinuous g)
    (φ : ι → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {l : Filter ι} (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) :
    TendstoUniformly (fun i => (φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
      g l := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuous_iff.mp hg (ε / 2) (half_pos hε)
  filter_upwards [hφ.eventually (gt_mem_nhds hδ)] with i hi x
  have hb := (φ i).dist_normed_convolution_le (μ := volume) (x₀ := x)
    hg.continuous.aestronglyMeasurable
    (fun y hy => (hgδ ((Metric.mem_ball.mp hy).trans hi)).le)
  exact (dist_comm _ _).trans_lt (hb.trans_lt (half_lt_self hε))

/-- A C¹ function with compact support in an open set `U` is the uniform limit, together
with its derivative, of C^∞ functions with compact support in `U`. -/
theorem section5_a01_gt811_exists_smooth_approx {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U) :
    ∃ F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ k, ContDiff ℝ ∞ (F k) ∧ HasCompactSupport (F k) ∧ tsupport (F k) ⊆ U) ∧
      TendstoUniformly F f atTop ∧
      TendstoUniformly (fun k => fderiv ℝ (F k)) (fderiv ℝ f) atTop := by
  obtain ⟨δ, hδ, hδU⟩ := hfc.isCompact.exists_cthickening_subset_open hU hfU
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun k =>
    { rIn := (δ / ((k : ℝ) + 1)) / 2
      rOut := δ / ((k : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := half_lt_self (by positivity) }
  have hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul δ
    rw [mul_zero] at h
    exact h.congr fun k => mul_one_div δ _
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k =>
    (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hD (k : ℕ) : fderiv ℝ (F k) =
      (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ f := by
    have hL : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompR
        (EuclideanSpace ℝ (Fin d)) = ContinuousLinearMap.lsmul ℝ ℝ := by
      ext r A
      rfl
    funext x
    have hh := (hfc.hasFDerivAt_convolution_right (μ := volume)
      (ContinuousLinearMap.lsmul ℝ ℝ)
      ((φ k).continuous_normed (μ := volume)).locallyIntegrable hf x).fderiv
    rw [hL] at hh
    exact hh
  have hDlim : TendstoUniformly (fun k => fderiv ℝ (F k)) (fderiv ℝ f) atTop := by
    simpa only [hD] using section5_a01_gt811_tendstoUniformly_bump_convolution
      ((hfc.fderiv ℝ).uniformContinuous_of_continuous
        (hf.continuous_fderiv one_ne_zero)) φ hφ
  have hsupp (k : ℕ) : tsupport (F k) ⊆ U := by
    refine (closure_minimal ?_ Metric.isClosed_cthickening).trans hδU
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp (support_convolution_subset _ hx)
    rw [ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right] at ha
    refine Metric.mem_cthickening_of_dist_le (a + b) b δ _ (subset_tsupport _ hb) ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    refine ha.le.trans (div_le_self hδ.le ?_)
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  refine ⟨F, fun k => ⟨?_, ?_, hsupp k⟩, ?_, hDlim⟩
  · exact (φ k).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ k).contDiff_normed hf.continuous.locallyIntegrable
  · exact (φ k).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hfc
  · exact section5_a01_gt811_tendstoUniformly_bump_convolution
      (hfc.uniformContinuous_of_continuous hf.continuous) φ hφ

/-- The derivative of a C¹ compactly supported function against an integrable vector field. -/
theorem section5_a01_gt811_integrable_fderiv_apply {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hW : Integrable W μ) :
    Integrable (fun t => (fderiv ℝ ψ t) (W t)) μ := by
  have hcont : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support (hc.fderiv ℝ)
  refine (hW.norm.const_mul C).mono' ?_ (ae_of_all _ fun t => ?_)
  · exact ContinuousLinearMap.aestronglyMeasurable_comp₂
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) hcont.aestronglyMeasurable
      hW.aestronglyMeasurable
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _))

/-- An integrable function times a continuous compactly supported function. -/
theorem section5_a01_gt811_integrable_mul_test {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Integrable h μ) :
    Integrable (fun t => h t * ψ t) μ := by
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hc
  refine (hh.norm.mul_const C).mono' (hh.aestronglyMeasurable.mul hψ.aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)

/-- A weak identity valid for C^∞ compactly supported tests in `U` holds for C¹ ones. -/
theorem section5_a01_gt811_weak_c1_of_smooth {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : Integrable W (volume.restrict U))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Integrable h (volume.restrict U))
    (hid : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∫ t, (fderiv ℝ φ t) (W t) ∂volume.restrict U) + ∫ t, h t * φ t ∂volume.restrict U = 0)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ U) :
    (∫ t, (fderiv ℝ ψ t) (W t) ∂volume.restrict U) + ∫ t, h t * ψ t ∂volume.restrict U = 0 := by
  obtain ⟨F, hF, hFlim, hDlim⟩ := section5_a01_gt811_exists_smooth_approx hU hψ hc hs
  have hcont : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  obtain ⟨C1, hC1⟩ := hcont.bounded_above_of_compact_support (hc.fderiv ℝ)
  obtain ⟨C0, hC0⟩ := hψ.continuous.bounded_above_of_compact_support hc
  have h1 : Tendsto (fun k => ∫ t, (fderiv ℝ (F k) t) (W t) ∂volume.restrict U) atTop
      (𝓝 (∫ t, (fderiv ℝ ψ t) (W t) ∂volume.restrict U)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => (C1 + 1) * ‖W t‖) ?_ ?_
      (hW.norm.const_mul _) ?_
    · exact Eventually.of_forall fun k => ContinuousLinearMap.aestronglyMeasurable_comp₂
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
        ((hF k).1.continuous_fderiv (by simp)).aestronglyMeasurable hW.aestronglyMeasurable
    · filter_upwards [Metric.tendstoUniformly_iff.mp hDlim 1 one_pos] with k hk
      refine ae_of_all _ fun t => (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have h1 := hk t
      rw [dist_eq_norm, norm_sub_rev] at h1
      have h2 := norm_sub_norm_le (fderiv ℝ (F k) t) (fderiv ℝ ψ t)
      linarith [hC1 t]
    · exact ae_of_all _ fun t =>
        ((ContinuousLinearMap.apply ℝ ℝ (W t)).continuous.tendsto _).comp (hDlim.tendsto_at t)
  have h2 : Tendsto (fun k => ∫ t, h t * F k t ∂volume.restrict U) atTop
      (𝓝 (∫ t, h t * ψ t ∂volume.restrict U)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖h t‖ * (C0 + 1)) ?_ ?_
      (hh.norm.mul_const _) ?_
    · exact Eventually.of_forall fun k =>
        hh.aestronglyMeasurable.mul (hF k).1.continuous.aestronglyMeasurable
    · filter_upwards [Metric.tendstoUniformly_iff.mp hFlim 1 one_pos] with k hk
      refine ae_of_all _ fun t => ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h1 := hk t
      rw [dist_eq_norm, norm_sub_rev] at h1
      have h2 := norm_sub_norm_le (F k t) (ψ t)
      linarith [hC0 t]
    · exact ae_of_all _ fun t => tendsto_const_nhds.mul (hFlim.tendsto_at t)
  have hzero (k : ℕ) : (∫ t, (fderiv ℝ (F k) t) (W t) ∂volume.restrict U) +
      ∫ t, h t * F k t ∂volume.restrict U = 0 :=
    hid (F k) (hF k).1 (hF k).2.1 (hF k).2.2
  exact tendsto_nhds_unique ((h1.add h2).congr hzero) tendsto_const_nhds

end PaperFormalization.Internal

end
