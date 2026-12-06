module

public import PaperFormalization.Internal.Section3RobinC1TestsStatement
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Mollify
public import PaperFormalization.Internal.CompactSmoothCutoff
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-! # C¹ tests in the frozen local Robin identity

The frozen weak Robin identity
`section3_is_local_robin_solution` quantifies over C^∞ tests vanishing on the lateral wall
`‖(Q (x - a)).fst‖ = R`. A compactly supported C¹ test vanishing on a collar
`R - η ≤ ‖(Q (x - a)).fst‖` has compact topological support inside the open cylinder
`‖(Q (x - a)).fst‖ < R`; its normalized bump convolutions are C^∞, supported in a fixed
compact thickening `L` inside the cylinder, and converge uniformly together with their
derivatives. The volume term passes to the limit because `∇u ∈ L² ⊆ L¹` on the bounded set
`W`; the face terms because a C^∞ cutoff `φ` that equals one on `L` and vanishes on the wall
is itself a frozen test, so `(T u - g i) φ` is integrable on each face measure and dominates
`(T u - g i) F_k` uniformly in `k`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped Topology ContDiff

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- Face terms of the C¹ extension: if `f φ` is integrable and `φ = 1` on a set `L`
containing the supports of `ψ` and of the uniform approximants `F k`, then `f ψ` is
integrable and `∫ f F k → ∫ f ψ`. -/
theorem section3_robin_c1_tests_face_limit {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} {F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {L : Set (EuclideanSpace ℝ (Fin d))}
    (hfφ : Integrable (fun x => f x * φ x) μ) (hφL : ∀ x ∈ L, φ x = 1)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψL : Function.support ψ ⊆ L)
    (hF : ∀ k, Continuous (F k)) (hFL : ∀ k, Function.support (F k) ⊆ L)
    (hlim : TendstoUniformly F ψ atTop) :
    Integrable (fun x => f x * ψ x) μ ∧
      Tendsto (fun k => ∫ x, f x * F k x ∂μ) atTop (𝓝 (∫ x, f x * ψ x ∂μ)) := by
  have key : ∀ G : EuclideanSpace ℝ (Fin d) → ℝ, Function.support G ⊆ L →
      (fun x => f x * G x) = fun x => (f x * φ x) * G x := by
    intro G hG
    funext x
    by_cases hx : G x = 0
    · simp [hx]
    · rw [hφL x (hG (Function.mem_support.mpr hx)), mul_one]
  obtain ⟨C0, hC0⟩ := hψ.bounded_above_of_compact_support hψc
  refine ⟨?_, ?_⟩
  · rw [key ψ hψL]
    exact section5_a01_gt811_integrable_mul_test hψ hψc hfφ
  · have hseq : (fun k => ∫ x, f x * F k x ∂μ) = fun k => ∫ x, (f x * φ x) * F k x ∂μ :=
      funext fun k => by rw [key (F k) (hFL k)]
    rw [hseq, key ψ hψL]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖f x * φ x‖ * (C0 + 1)) ?_ ?_ (hfφ.norm.mul_const _) ?_
    · exact Eventually.of_forall fun k =>
        hfφ.aestronglyMeasurable.mul (hF k).aestronglyMeasurable
    · filter_upwards [Metric.tendstoUniformly_iff.mp hlim 1 one_pos] with k hk
      refine ae_of_all _ fun x => ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h1 := hk x
      rw [dist_eq_norm, norm_sub_rev] at h1
      have h2 := norm_sub_norm_le (F k x) (ψ x)
      linarith [hC0 x]
    · exact ae_of_all _ fun x => tendsto_const_nhds.mul (hlim.tendsto_at x)

/-- Volume term of the C¹ extension: uniform convergence of the derivatives of the
approximants passes to the limit in `∫ DF_k(V)` for an integrable vector field `V`. -/
theorem section3_robin_c1_tests_volume_limit {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hV : Integrable V μ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    {F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hF : ∀ k, ContDiff ℝ ∞ (F k))
    (hDlim : TendstoUniformly (fun k => fderiv ℝ (F k)) (fderiv ℝ ψ) atTop) :
    Tendsto (fun k => ∫ x, (fderiv ℝ (F k) x) (V x) ∂μ) atTop
      (𝓝 (∫ x, (fderiv ℝ ψ x) (V x) ∂μ)) := by
  have hcont : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  obtain ⟨C1, hC1⟩ := hcont.bounded_above_of_compact_support (hψc.fderiv ℝ)
  refine tendsto_integral_filter_of_dominated_convergence (fun x => (C1 + 1) * ‖V x‖) ?_ ?_
    (hV.norm.const_mul _) ?_
  · exact Eventually.of_forall fun k => ContinuousLinearMap.aestronglyMeasurable_comp₂
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      ((hF k).continuous_fderiv (by simp)).aestronglyMeasurable hV.aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformly_iff.mp hDlim 1 one_pos] with k hk
    refine ae_of_all _ fun x => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h1 := hk x
    rw [dist_eq_norm, norm_sub_rev] at h1
    have h2 := norm_sub_norm_le (fderiv ℝ (F k) x) (fderiv ℝ ψ x)
    linarith [hC1 x]
  · exact ae_of_all _ fun x =>
      ((ContinuousLinearMap.apply ℝ ℝ (V x)).continuous.tendsto _).comp (hDlim.tendsto_at x)

/-- A test vanishing on the collar `R - η ≤ ‖(Q (x - a)).fst‖` has topological support in
the open lateral cylinder `‖(Q (x - a)).fst‖ < R`. -/
theorem section3_robin_c1_tests_tsupport_subset {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {R η : ℝ} (hη : 0 < η) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψη : ∀ x : EuclideanSpace ℝ (Fin n), R - η ≤ ‖(Q (x - a)).fst‖ → ψ x = 0) :
    tsupport ψ ⊆ {x | ‖(Q (x - a)).fst‖ < R} := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin n) => ‖(Q (x - a)).fst‖ :=
    continuous_norm.comp ((WithLp.continuous_fst 2 _ _).comp
      (Q.continuous.comp (continuous_id.sub continuous_const)))
  have hcl : IsClosed {x : EuclideanSpace ℝ (Fin n) | ‖(Q (x - a)).fst‖ ≤ R - η} :=
    isClosed_le hc continuous_const
  refine (closure_minimal (fun x hx => ?_) hcl).trans fun x hx => ?_
  · show ‖(Q (x - a)).fst‖ ≤ R - η
    by_contra hlt
    exact Function.mem_support.mp hx (hψη x (not_le.mp hlt).le)
  · have hx' : ‖(Q (x - a)).fst‖ ≤ R - η := hx
    show ‖(Q (x - a)).fst‖ < R
    linarith

/-- The frozen weak Robin identity extends from C^∞ tests vanishing on the lateral
wall to compactly supported C¹ tests vanishing on a collar of the wall. -/
theorem section3_robin_c1_tests : section3_robin_c1_tests_statement := by
  intro n hn W hb hl a Q ε R γ h g u hsol T faceMeasure ψ hψ hψc hcollar
  obtain ⟨η, hη, hψη⟩ := hcollar
  set U : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖(Q (x - a)).fst‖ < R}
  have hUo : IsOpen U := isOpen_lt
    (continuous_norm.comp ((WithLp.continuous_fst 2 _ _).comp
      (Q.continuous.comp (continuous_id.sub continuous_const)))) continuous_const
  have hKU : tsupport ψ ⊆ U := section3_robin_c1_tests_tsupport_subset a Q hη hψη
  obtain ⟨δ, hδ, hδU⟩ := hψc.isCompact.exists_cthickening_subset_open hUo hKU
  have hLc : IsCompact (Metric.cthickening (δ / 2) (tsupport ψ)) :=
    hψc.isCompact.cthickening
  have hLU : Metric.cthickening (δ / 2) (tsupport ψ) ⊆ U :=
    (Metric.cthickening_mono (half_le_self hδ.le) _).trans hδU
  obtain ⟨φ, hφs, -, hφU, hφone, -, -⟩ :=
    exists_contDiff_compact_cutoff_of_isCompact (U := ⟨U, hUo⟩) hLc hLU
  have hφL : ∀ x ∈ Metric.cthickening (δ / 2) (tsupport ψ), φ x = 1 :=
    fun x hx => hφone.self_of_nhdsSet hx
  obtain ⟨F, hF, hFlim, hDlim⟩ := section5_a01_gt811_exists_smooth_approx
    (Metric.isOpen_thickening (δ := δ / 2) (E := tsupport ψ)) hψ hψc
    (Metric.self_subset_thickening (half_pos hδ) _)
  have hFL (k : ℕ) : tsupport (F k) ⊆ Metric.cthickening (δ / 2) (tsupport ψ) :=
    (hF k).2.2.trans (Metric.thickening_subset_cthickening _ _)
  have hwall : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, tsupport f ⊆ U →
      ∀ x : EuclideanSpace ℝ (Fin n), ‖(Q (x - a)).fst‖ = R → f x = 0 := by
    intro f hf x hx
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have hlt : ‖(Q (x - a)).fst‖ < R := hf hmem
    linarith
  have hφsol := hsol φ hφs (hwall φ hφU)
  have hFsol := fun k => hsol (F k) (hF k).1 (hwall (F k) ((hFL k).trans hLU))
  have : IsFiniteMeasure (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hV : Integrable (fun x => u.val.snd x)
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp u.val.snd).integrable one_le_two
  have hface := fun i : Fin 2 =>
    section3_robin_c1_tests_face_limit (hφsol.2.1 i) hφL hψ.continuous hψc
      ((subset_tsupport ψ).trans (Metric.self_subset_cthickening _))
      (fun k => (hF k).1.continuous) (fun k => (subset_tsupport _).trans (hFL k)) hFlim
  refine ⟨section5_a01_gt811_integrable_fderiv_apply hψ hψc hV, fun i => (hface i).1, ?_⟩
  have hvol := section3_robin_c1_tests_volume_limit hV hψ hψc (fun k => (hF k).1) hDlim
  have hsum := hvol.add (tendsto_finsetSum (Finset.univ : Finset (Fin 2))
    fun i _ => (hface i).2.const_mul γ⁻¹)
  exact tendsto_nhds_unique (hsum.congr fun k => (hFsol k).2.2) tendsto_const_nhds

end PaperFormalization.Internal

end
