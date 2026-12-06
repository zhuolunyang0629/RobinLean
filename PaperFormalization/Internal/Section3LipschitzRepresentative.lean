module

public import PaperFormalization.Internal.Section3RepresentativeStatements
public import PaperFormalization.Internal.Section3RepresentativeLocal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-!
# Lipschitz representative from a bounded weak gradient on a convex open set

On the thickening of the segment between two points where the mollifications converge, the
mollifications are M-Lipschitz (mean value inequality), so the function is M-Lipschitz on a
full-measure subset of the domain; McShane's extension gives the representative.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Convolution ContDiff Topology
open ContinuousLinearMap
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

/-- At two points of a convex domain where the mollifications converge, the function
satisfies the M-Lipschitz inequality. -/
theorem section3_lipschitz_pair {n : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hconv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin n))))
    (hfG : has_weak_gradient_on U f G)
    (hM : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))), ‖G x‖ ≤ M)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (U : Set (EuclideanSpace ℝ (Fin n))))
    (hy : y ∈ (U : Set (EuclideanSpace ℝ (Fin n))))
    (hxt : Tendsto (fun k => section3RepMollify f k x) atTop (𝓝 (f x)))
    (hyt : Tendsto (fun k => section3RepMollify f k y) atTop (𝓝 (f y))) :
    |f x - f y| ≤ M * ‖x - y‖ := by
  set K : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ {x, y} with hKdef
  have hK : IsCompact K := ((Set.finite_singleton y).insert x).isCompact_convexHull ℝ
  have hKU : K ⊆ (U : Set (EuclideanSpace ℝ (Fin n))) :=
    convexHull_min (insert_subset_iff.2 ⟨hx, singleton_subset_iff.2 hy⟩) hconv
  have hxK : x ∈ K := subset_convexHull ℝ _ (mem_insert x _)
  have hyK : y ∈ K := subset_convexHull ℝ _ (mem_insert_of_mem x (mem_singleton y))
  obtain ⟨δ, hδ, hsub, hsmooth, -⟩ := section3_rep_local hfG hK hKU
  have hC : Convex ℝ (thickening δ K) := (convex_convexHull ℝ _).thickening δ
  have hxC : x ∈ thickening δ K := self_subset_thickening hδ K hxK
  have hyC : y ∈ thickening δ K := self_subset_thickening hδ K hyK
  have hbound : ∀ᶠ k in atTop,
      |section3RepMollify f k x - section3RepMollify f k y| ≤ M * ‖x - y‖ := by
    filter_upwards [eventually_section3RepBump_rOut_lt (d := n) hδ] with k hk
    have hgrad : ∀ z ∈ thickening δ K,
        ‖∫ w, (section3RepBump (d := n) k).normed volume w • G (z - w)‖ ≤ M := by
      intro z hz
      have hballU : ball z (section3RepBump (d := n) k).rOut ⊆
          (U : Set (EuclideanSpace ℝ (Fin n))) :=
        ((ball_subset_thickening hz _).trans (thickening_thickening_subset _ _ _)).trans
          ((thickening_mono (by linarith) _).trans hsub)
      have h := section3_rep_conv_sub_norm_le k z 0 M (hsmooth k hk z hz).1
        (by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hballU hM] with u hu
          simpa using hu)
      simpa using h
    have hmv := hC.norm_image_sub_le_of_norm_fderiv_le (f := section3RepMollify f k) (C := M)
      (fun z hz => (hsmooth k hk z hz).2.differentiableAt)
      (fun z hz => by
        rw [(hasGradientAt_iff_hasFDerivAt.1 (hsmooth k hk z hz).2).fderiv,
          LinearIsometryEquiv.norm_map]
        exact hgrad z hz)
      hyC hxC
    simpa [Real.norm_eq_abs] using hmv
  exact le_of_tendsto ((hxt.sub hyt).abs) hbound

/-- The Lipschitz representative lemma with implicit data: McShane extension of the restriction to the convergence set. -/
theorem section3_lipschitz_representative_aux {n : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hconv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin n))))
    (hfG : has_weak_gradient_on U f G)
    (hM : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))), ‖G x‖ ≤ M) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (U : Set (EuclideanSpace ℝ (Fin n))),
        |v x - v y| ≤ M * ‖x - y‖) ∧
      v =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] f := by
  rcases (U : Set (EuclideanSpace ℝ (Fin n))).eq_empty_or_nonempty with hU | hU
  · refine ⟨f, fun x hx => ?_, Filter.EventuallyEq.rfl⟩
    rw [hU] at hx
    exact absurd hx (notMem_empty x)
  have hM0 : 0 ≤ M := by
    have : (ae (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))).NeBot :=
      ae_restrict_neBot.2 (U.isOpen.measure_ne_zero volume hU)
    obtain ⟨x, hx⟩ := hM.exists
    exact (norm_nonneg _).trans hx
  have hae := section3_rep_ae_tendsto hfG
  set S : Set (EuclideanSpace ℝ (Fin n)) := {z | z ∈ (U : Set (EuclideanSpace ℝ (Fin n))) ∧
    Tendsto (fun k => section3RepMollify f k z) atTop (𝓝 (f z))} with hSdef
  have hLip : LipschitzOnWith (Real.toNNReal M) f S := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hM0]
    exact section3_lipschitz_pair hconv hfG hM hx.1 hy.1 hx.2 hy.2
  obtain ⟨v, hv, hvf⟩ := hLip.extend_real
  refine ⟨v, fun x _ y _ => ?_, ?_⟩
  · have h := hv.dist_le_mul x y
    rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hM0] at h
  · filter_upwards [hae, ae_restrict_mem U.isOpen.measurableSet] with z hz hzU
    exact (hvf ⟨hzU, hz⟩).symm

/-- Statement of the Lipschitz representative lemma. -/
theorem section3_lipschitz_representative : section3_lipschitz_representative_statement :=
  fun _ _ _ _ _ hconv hfG hM => section3_lipschitz_representative_aux hconv hfG hM

end PaperFormalization.Internal

end
