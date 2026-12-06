module

public import PaperFormalization.Internal.Section3RepresentativeMollify
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import PaperFormalization.Internal.H1ConvolutionLeft
import PaperFormalization.Internal.H1InteriorCutoff
import PaperFormalization.Internal.CompactSmoothCutoff
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local smoothing for the Section 3 representative lemmas

Near a compact subset of the domain, a compact cutoff turns the weak gradient into a
whole-space one, so the mollifications are differentiable with the mollified weak gradient
as gradient and converge almost everywhere; a local-to-global null-set argument gives
almost-everywhere convergence on the whole domain.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Convolution ContDiff Topology
open ContinuousLinearMap
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

/-- Local smoothing near a compact subset of the domain. -/
theorem section3_rep_local {d : ℕ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfG : has_weak_gradient_on U f G) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hKU : K ⊆ (U : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ δ : ℝ, 0 < δ ∧ thickening (2 * δ) K ⊆ (U : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∀ k : ℕ, (section3RepBump (d := d) k).rOut < δ → ∀ z ∈ thickening δ K,
        Integrable (fun w => (section3RepBump (d := d) k).normed volume w • G (z - w)) ∧
        HasGradientAt (section3RepMollify f k)
          (∫ w, (section3RepBump (d := d) k).normed volume w • G (z - w)) z) ∧
      ∀ᵐ z ∂volume.restrict (thickening δ K),
        Tendsto (fun k => section3RepMollify f k z) atTop (𝓝 (f z)) := by
  classical
  obtain ⟨δ₀, hδ₀, hδ₀U⟩ := hK.exists_cthickening_subset_open U.isOpen hKU
  set K₂ : Set (EuclideanSpace ℝ (Fin d)) := cthickening δ₀ K with hK₂def
  have hK₂ : IsCompact K₂ := hK.cthickening
  obtain ⟨χ, hχ, hcχ, hsχ, hχone, -, hχgrad⟩ :=
    exists_contDiff_compact_cutoff_of_isCompact (U := U) hK₂ hδ₀U
  have hχval (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ K₂) : χ y = 1 :=
    (hχone.filter_mono (nhds_le_nhdsSet hy)).eq_of_nhds
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun y => χ y * f y with hFdef
  set G' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y => χ y • G y + f y • gradient χ y with hG'def
  have hFG : has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) F G' :=
    has_weak_gradient_on_univ_mul_contDiff_of_tsupport_subset hfG hχ hcχ hsχ
  have hFli : LocallyIntegrable F volume := locallyIntegrableOn_univ.mp hFG.1
  have hGli : LocallyIntegrable G' volume := locallyIntegrableOn_univ.mp hFG.2.1
  have hFeq (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ K₂) : F y = f y := by
    simp [hFdef, hχval y hy]
  have hGeq (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ K₂) : G' y = G y := by
    simp [hG'def, hχval y hy, hχgrad y hy]
  have hδ : 0 < δ₀ / 2 := by positivity
  have hgeom (k : ℕ) (hk : (section3RepBump (d := d) k).rOut < δ₀ / 2)
      (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ thickening (δ₀ / 2) K)
      (w : EuclideanSpace ℝ (Fin d))
      (hw : (section3RepBump (d := d) k).normed volume w ≠ 0) : z - w ∈ K₂ := by
    have hsupp : w ∈ Function.support ((section3RepBump (d := d) k).normed volume) := hw
    rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right] at hsupp
    obtain ⟨y, hyK, hzy⟩ := mem_thickening_iff.1 hz
    apply thickening_subset_cthickening δ₀ K
    rw [mem_thickening_iff]
    refine ⟨y, hyK, ?_⟩
    have htri : dist (z - w) y ≤ dist z y + ‖w‖ := by
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖z - w - y‖ = ‖(z - y) - w‖ := by congr 1; abel
        _ ≤ ‖z - y‖ + ‖w‖ := norm_sub_le _ _
    linarith
  have hmeq (k : ℕ) (hk : (section3RepBump (d := d) k).rOut < δ₀ / 2)
      (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ thickening (δ₀ / 2) K) :
      section3RepMollify f k z =
        ∫ w, (section3RepBump (d := d) k).normed volume w * F (z - w) := by
    unfold section3RepMollify
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases hw : (section3RepBump (d := d) k).normed volume w = 0
    · simp [hw]
    · simp only [hFeq _ (hgeom k hk z hz w hw)]
  have hgeq (k : ℕ) (hk : (section3RepBump (d := d) k).rOut < δ₀ / 2)
      (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ thickening (δ₀ / 2) K) :
      (fun w => (section3RepBump (d := d) k).normed volume w • G (z - w)) =
        fun w => (section3RepBump (d := d) k).normed volume w • G' (z - w) := by
    funext w
    by_cases hw : (section3RepBump (d := d) k).normed volume w = 0
    · simp [hw]
    · rw [hGeq _ (hgeom k hk z hz w hw)]
  refine ⟨δ₀ / 2, hδ, ?_, ?_, ?_⟩
  · have h2 : 2 * (δ₀ / 2) = δ₀ := by ring
    rw [h2]
    exact (thickening_subset_cthickening δ₀ K).trans hδ₀U
  · intro k hk z hz
    have hsmooth := contDiff_and_hasGradientAt_convolution_left hFG
      ((section3RepBump (d := d) k).contDiff_normed (μ := volume))
      ((section3RepBump (d := d) k).hasCompactSupport_normed (μ := volume))
    refine ⟨?_, ?_⟩
    · rw [hgeq k hk z hz]
      have hex := ((section3RepBump (d := d) k).hasCompactSupport_normed
        (μ := volume)).convolutionExists_left (lsmul ℝ ℝ)
        ((section3RepBump (d := d) k).continuous_normed) hGli z
      simpa only [ConvolutionExistsAt, lsmul_apply] using hex
    · rw [hgeq k hk z hz]
      refine (hsmooth.2 z).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_thickening.mem_nhds hz] with z' hz'
      exact hmeq k hk z' hz'
  · have hconvAe : ∀ᵐ z ∂volume, Tendsto (fun k : ℕ =>
        ((section3RepBump (d := d) k).normed volume ⋆[lsmul ℝ ℝ, volume] F) z) atTop
          (𝓝 (F z)) :=
      ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
        (φ := fun k => section3RepBump (d := d) k) (l := atTop) (K := 2)
        tendsto_section3RepBump_rOut
        (Eventually.of_forall fun k => section3RepBump_rOut_le k) hFli
    rw [ae_restrict_iff' isOpen_thickening.measurableSet]
    filter_upwards [hconvAe] with z hz hzT
    have hzK₂ : z ∈ K₂ :=
      thickening_subset_cthickening δ₀ K (thickening_mono (by linarith) K hzT)
    rw [← hFeq z hzK₂]
    refine hz.congr' ?_
    filter_upwards [eventually_section3RepBump_rOut_lt (d := d) hδ] with k hk
    rw [hmeq k hk z hzT, convolution_def]
    simp only [lsmul_apply, smul_eq_mul]

/-- The mollifications converge to `f` almost everywhere on the domain. -/
theorem section3_rep_ae_tendsto {d : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfG : has_weak_gradient_on U f G) :
    ∀ᵐ z ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))),
      Tendsto (fun k => section3RepMollify f k z) atTop (𝓝 (f z)) := by
  rw [ae_restrict_iff' U.isOpen.measurableSet, ae_iff]
  apply measure_null_of_locally_null
  intro x hx
  have hxU : x ∈ (U : Set (EuclideanSpace ℝ (Fin d))) := (not_imp.1 hx).1
  obtain ⟨δ, hδ, -, -, hae⟩ :=
    section3_rep_local hfG isCompact_singleton (singleton_subset_iff.2 hxU)
  refine ⟨_, inter_mem_nhdsWithin _
    (isOpen_thickening.mem_nhds (self_subset_thickening hδ _ (mem_singleton x))), ?_⟩
  rw [ae_restrict_iff' isOpen_thickening.measurableSet, ae_iff] at hae
  refine measure_mono_null ?_ hae
  intro z hz
  simp only [mem_inter_iff, mem_ofPred_eq] at hz ⊢
  exact fun h => hz.1 fun _ => h hz.2

end PaperFormalization.Internal

end
