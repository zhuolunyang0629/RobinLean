module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PaperFormalization.Internal.SmoothH1Realization
import PaperFormalization.Internal.SmoothH1
import PaperFormalization.Internal.WeakGradientBasic
import PaperFormalization.Internal.LipschitzBoundaryMeasure
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic
/-!
# The boundary trace agrees with C¹ compactly supported representatives

Normalized smooth bump convolutions converge uniformly together with their
classical gradients. Finite-measure L² estimates transfer this to the H¹ graph
and to the boundary. The smooth characterization and continuity of the trace
then identify its value on every ambient C¹ compactly supported representative.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped Topology ContDiff Convolution ENNReal
namespace PaperFormalization.Internal

/-- Normalized bump convolution converges uniformly on uniformly continuous functions. -/
private theorem tendstoUniformly_normed_bump_convolution
    {d : ℕ} {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : EuclideanSpace ℝ (Fin d) → E} (hg : UniformContinuous g)
    (φ : ι → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {l : Filter ι} (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) :
    TendstoUniformly (fun i => (φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) g l := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuous_iff.mp hg (ε / 2) (half_pos hε)
  filter_upwards [hφ.eventually (gt_mem_nhds hδ)] with i hi x
  have hb := (φ i).dist_normed_convolution_le (μ := volume) (x₀ := x) hg.continuous.aestronglyMeasurable
    (fun y hy => (hgδ ((Metric.mem_ball.mp hy).trans hi)).le)
  exact (dist_comm _ _).trans_lt (hb.trans_lt (half_lt_self hε))

/-- Uniform convergence of representatives implies L² convergence on a finite measure. -/
private theorem tendsto_Lp_of_tendstoUniformly_representatives
    {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} [IsFiniteMeasure μ] {l : Filter ι}
    {F : ι → α → E} {f : α → E} (hF : TendstoUniformly F f l)
    (V : ι → Lp E 2 μ) (v : Lp E 2 μ)
    (hV : ∀ i, (V i : α → E) =ᵐ[μ] F i) (hv : (v : α → E) =ᵐ[μ] f) :
    Tendsto V l (𝓝 v) := by
  let C : ℝ := (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹
  have hC : 0 ≤ C := Real.rpow_nonneg (by positivity) _
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / (C + 1) := div_pos hε (by positivity)
  filter_upwards [Metric.tendstoUniformly_iff.mp hF _ hδ] with i hi
  have hb : dist (V i) v ≤ C * (ε / (C + 1)) := by
    rw [dist_eq_norm]
    apply Lp.norm_le_of_ae_bound hδ.le
    filter_upwards [Lp.coeFn_sub (V i) v, hV i, hv] with x hx hxV hxv
    rw [hx]
    change ‖V i x - v x‖ ≤ ε / (C + 1)
    rw [hxV, hxv, ← dist_eq_norm]
    exact (dist_comm _ _).trans_le (hi x).le
  have hs : C * (ε / (C + 1)) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith only [hε]
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hb.trans_lt hs

/-- Ambient C¹ compactly supported functions admit simultaneous uniform smooth
approximation of their values and classical gradients. -/
private theorem exists_smooth_compact_sequence_tendstoUniformly_gradient
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∃ F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ k, ContDiff ℝ ∞ (F k) ∧ HasCompactSupport (F k)) ∧
      TendstoUniformly F f atTop ∧
      TendstoUniformly (fun k => gradient (F k)) (gradient f) atTop := by
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun k =>
    { rIn := (1 / ((k : ℝ) + 1)) / 2
      rOut := 1 / ((k : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := half_lt_self (by positivity) }
  have hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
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
    simpa only [hD] using tendstoUniformly_normed_bump_convolution
      ((hfc.fderiv ℝ).uniformContinuous_of_continuous
        (hf.continuous_fderiv one_ne_zero)) φ hφ
  refine ⟨F, ?_, ?_, ?_⟩
  · intro k
    exact ⟨(φ k).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ k).contDiff_normed hf.continuous.locallyIntegrable,
      (φ k).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hfc⟩
  · exact tendstoUniformly_normed_bump_convolution (hfc.uniformContinuous_of_continuous hf.continuous) φ hφ
  · exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.isometry.uniformContinuous
      |>.comp_tendstoUniformly hDlim


open PaperFormalization.Sobolev

/-- A continuous trace with the smooth compact support characterization agrees
almost everywhere on the boundary with every ambient C¹ compactly supported representative. -/
theorem boundary_trace_ae_eq_of_contDiff_one
    {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : PaperFormalization.Geometry.has_lipschitz_boundary Ω)
    (T : ↥(PaperFormalization.Sobolev.h1_subspace Ω) →L[ℝ]
      Lp ℝ 2 ((MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (hT : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ u : ↥(PaperFormalization.Sobolev.h1_subspace Ω),
        (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f →
        (T u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))] f)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (u : ↥(PaperFormalization.Sobolev.h1_subspace Ω))
    (hu : (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f) :
    (T u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))] f := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let σ : Measure (EuclideanSpace ℝ (Fin n)) :=
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ_bounded.measure_lt_top.ne
  let : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr
    (euclideanHausdorffMeasure_frontier_lt_top_of_has_lipschitz_boundary
      hΩ_bounded hΩ_lipschitz).ne
  obtain ⟨F, hF, hFlim, hGlim⟩ := exists_smooth_compact_sequence_tendstoUniformly_gradient hf hfc
  obtain ⟨e, he, -⟩ := exists_linearMap_testFunction_h1_subspace Ω
  let ψ (k : ℕ) : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤ :=
    ⟨F k, (hF k).1, (hF k).2, by simp⟩
  let W : ℕ → h1_subspace Ω := fun k => e (ψ k)
  have hWs (k : ℕ) : ((W k).val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ] F k :=
    (he (ψ k)).1
  have hWg (k : ℕ) : ((W k).val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[μ] gradient (F k) := (he (ψ k)).2
  have hweak : has_weak_gradient_on Ω f u.val.snd :=
    (has_weak_gradient_on_congr_ae hu Filter.EventuallyEq.rfl).mp u.property
  have hug : (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[μ]
      gradient f := ae_eq_of_has_weak_gradient_on hweak
        (has_weak_gradient_on_gradient_of_contDiff Ω hf)
  have hscalar : Tendsto (fun k => (W k).val.fst) atTop (𝓝 u.val.fst) :=
    tendsto_Lp_of_tendstoUniformly_representatives hFlim _ _ hWs hu
  have hvector : Tendsto (fun k => (W k).val.snd) atTop (𝓝 u.val.snd) :=
    tendsto_Lp_of_tendstoUniformly_representatives hGlim _ _ hWg hug
  have hdist (k : ℕ) : dist (W k) u =
      Real.sqrt (dist (W k).val.fst u.val.fst ^ 2 + dist (W k).val.snd u.val.snd ^ 2) := by
    calc
      dist (W k) u = dist (W k).val u.val := rfl
      _ = _ := WithLp.prod_dist_eq_of_L2 _ _
  have hWlim : Tendsto W atTop (𝓝 u) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hs := tendsto_iff_dist_tendsto_zero.mp hscalar
    have hg := tendsto_iff_dist_tendsto_zero.mp hvector
    simpa only [hdist, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_zero] using
      ((hs.pow 2).add (hg.pow 2)).sqrt
  have hfLp : MemLp f 2 σ :=
    memLp_frontier_of_continuousOn hΩ_bounded hΩ_lipschitz hf.continuous.continuousOn 2
  have hboundary : Tendsto (fun k => T (W k)) atTop (𝓝 (hfLp.toLp f)) :=
    tendsto_Lp_of_tendstoUniformly_representatives hFlim _ _
      (fun k => hT (F k) (hF k).1 (hF k).2 (W k) (hWs k)) hfLp.coeFn_toLp
  have heq : T u = hfLp.toLp f :=
    tendsto_nhds_unique ((T.continuous.tendsto u).comp hWlim) hboundary
  rw [heq]
  exact hfLp.coeFn_toLp

end PaperFormalization.Internal
