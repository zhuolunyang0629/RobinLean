module

public import PaperFormalization.Internal.Section5UHLocalTraceMulH1
public import PaperFormalization.Internal.H1SmoothDensity
public import PaperFormalization.Internal.Section2AdequacyHelpers
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import Mathlib.Topology.DenseEmbedding

/-! # The boundary trace commutes with multiplication by a smooth cutoff

Proved on smooth compactly supported test functions and extended by density. -/

set_option autoImplicit false

open MeasureTheory
open PaperFormalization.Sobolev
open scoped ContDiff

public section

namespace PaperFormalization.Internal

theorem section5UH_boundary_trace_mul_cutoff {n : ℕ} (hn : 2 ≤ n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (M : ↥(h1_subspace W) →L[ℝ] ↥(h1_subspace W))
    (hM : ∀ u, ((M u).val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        fun x => χ x * (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x)
    (u : ↥(h1_subspace W)) :
    (Section2.boundary_trace n hn W hb hl (M u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))]
      fun x => χ x * (Section2.boundary_trace n hn W hb hl u : EuclideanSpace ℝ (Fin n) → ℝ) x := by
  refine (section5UH_exists_bound_of_contDiff_hasCompactSupport hχ hc).elim fun C hC => ?_
  refine (section5UH_exists_lp_mul_clm
    ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n)))))
    hχ.continuous.aestronglyMeasurable hC).elim fun Aσ hAσ => ?_
  refine (exists_denseRange_linearMap_testFunction_h1_subspace hb hl).elim fun e he => ?_
  have hdense := he.2.2
  have he := he.1
  have hTchar := Section2Adequacy.boundary_trace_has_characterization n hn W hb hl
  have key : ⇑(Aσ.comp (Section2.boundary_trace n hn W hb hl)) =
      ⇑((Section2.boundary_trace n hn W hb hl).comp M) := by
    refine hdense.equalizer (Aσ.comp (Section2.boundary_trace n hn W hb hl)).continuous
      ((Section2.boundary_trace n hn W hb hl).comp M).continuous ?_
    funext φ
    apply Lp.ext
    have h1 := (he φ).1
    have hs : ContDiff ℝ ∞ (fun x => χ x * φ x) := hχ.mul φ.contDiff
    have hcs : HasCompactSupport (fun x => χ x * φ x) := φ.hasCompactSupport.mul_left
    have hMφ : ((M (e φ)).val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] fun x => χ x * φ x := by
      filter_upwards [hM (e φ), h1] with x hx1 hx2
      rw [hx1, hx2]
    have hT1 := hTchar (fun x => χ x * φ x) hs hcs (M (e φ)) hMφ
    have hT2 := hTchar φ φ.contDiff φ.hasCompactSupport (e φ) h1
    filter_upwards [hAσ (Section2.boundary_trace n hn W hb hl (e φ)), hT1, hT2] with x a b c
    change (Aσ (Section2.boundary_trace n hn W hb hl (e φ)) : EuclideanSpace ℝ (Fin n) → ℝ) x =
      (Section2.boundary_trace n hn W hb hl (M (e φ)) : EuclideanSpace ℝ (Fin n) → ℝ) x
    exact a.trans ((congrArg (fun t => χ x * t) c).trans b.symm)
  have hu := congrFun key u
  exact (Lp.ext_iff.mp hu).symm.trans (hAσ _)

end PaperFormalization.Internal
