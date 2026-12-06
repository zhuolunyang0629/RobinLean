module

public import PaperFormalization.Frozen.Section2BoundaryTraceCharacterization
public import PaperFormalization.Internal.TraceLocalityRestriction
import PaperFormalization.Internal.H1SmoothDensity
import PaperFormalization.Internal.H1Representative
import Mathlib.Topology.DenseEmbedding

/-!
# Locality of the actual boundary trace under domain inclusion

Both traces restrict continuously to L² on the common frontier. Their values
agree on the dense range of ambient smooth compactly supported functions,
so continuity identifies them on every H¹ function and its restriction.
-/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

/-- Traces of a function and its H¹ restriction agree on the common frontier. -/
theorem boundary_trace_ae_eq_of_le
    {n : ℕ} (hn : 2 ≤ n) {W Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} (hWΩ : W ≤ Ω)
    (hW_bounded : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hW_lipschitz : Geometry.has_lipschitz_boundary W)
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (w : ↥(h1_subspace Ω)) (v : ↥(h1_subspace W))
    (hv : (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ)) :
    (Section2.boundary_trace n hn W hW_bounded hW_lipschitz v : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (frontier (W : Set (EuclideanSpace ℝ (Fin n))) ∩ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    (Section2.boundary_trace n hn Ω hΩ_bounded hΩ_lipschitz w : EuclideanSpace ℝ (Fin n) → ℝ) := by
  let σ := fun Z : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Z : Set (EuclideanSpace ℝ (Fin n))))
  let μ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
    (frontier (W : Set (EuclideanSpace ℝ (Fin n))) ∩ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  have hmW : μ ≤ σ W := Measure.restrict_mono_set _ Set.inter_subset_left
  have hmΩ : μ ≤ σ Ω := Measure.restrict_mono_set _ Set.inter_subset_right
  let TW := Section2.boundary_trace n hn W hW_bounded hW_lipschitz
  let TΩ := Section2.boundary_trace n hn Ω hΩ_bounded hΩ_lipschitz
  have hTW := (Section2.boundary_trace_characterization n hn W hW_bounded hW_lipschitz TW).mpr rfl
  have hTΩ := (Section2.boundary_trace_characterization n hn Ω hΩ_bounded hΩ_lipschitz TΩ).mpr rfl
  exact (exists_h1_restriction_clm hWΩ).elim fun R hR =>
    (exists_lp_restriction_clm (E := ℝ) hmW).elim fun A hA =>
    (exists_lp_restriction_clm (E := ℝ) hmΩ).elim fun B hB =>
    (exists_denseRange_linearMap_testFunction_h1_subspace hΩ_bounded hΩ_lipschitz).elim fun e he => by
      have hvR : v = R w := by
        have hs : v.val.fst = (R w).val.fst := Lp.ext (hv.trans (hR.2 w).1.symm)
        have hweak : has_weak_gradient_on W v.val.fst (R w).val.snd := by
          rw [hs]
          exact (R w).property
        have hg := lp_eq_of_has_weak_gradient_on v.val.fst v.property hweak
        apply Subtype.ext
        exact (WithLp.ofLp_injective 2) (Prod.ext hs hg)
      let F := A.comp (TW.comp R)
      let H := B.comp TΩ
      have heq : (F : h1_subspace Ω → Lp ℝ 2 μ) = H := by
        apply he.2.2.equalizer F.continuous H.continuous
        funext φ
        apply Lp.ext
        have hwφ := (he.1 φ).1
        have hrφ := ((hR.2 (e φ)).1).trans (hwφ.filter_mono
          (ae_mono (Measure.restrict_mono_set volume hWΩ)))
        have hleft := (hTW φ φ.contDiff φ.hasCompactSupport (R (e φ)) hrφ).filter_mono (ae_mono hmW)
        have hright := (hTΩ φ φ.contDiff φ.hasCompactSupport (e φ) hwφ).filter_mono (ae_mono hmΩ)
        exact (hA.2 (TW (R (e φ)))).trans (hleft.trans (hright.symm.trans (hB.2 (TΩ (e φ))).symm))
      have hw : F w = H w := congrFun heq w
      have hae : (F w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ] H w :=
        Filter.EventuallyEq.of_eq (congrArg
          (fun z : Lp ℝ 2 μ => (z : EuclideanSpace ℝ (Fin n) → ℝ)) hw)
      have htrace : (TW v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ] TW (R w) :=
        Filter.EventuallyEq.of_eq (congrArg
          (fun z : h1_subspace W => (TW z : EuclideanSpace ℝ (Fin n) → ℝ)) hvR)
      exact htrace.trans ((hA.2 (TW (R w))).symm.trans (hae.trans (hB.2 (TΩ w))))

end PaperFormalization.Internal

end
