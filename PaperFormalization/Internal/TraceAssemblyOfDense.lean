module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Geometry.Euclidean.Volume.Measure
import PaperFormalization.Internal.SmoothSurfaceRealization
import PaperFormalization.Internal.H1GraphAlgebra
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Conditional assembly of the boundary trace from a dense realization

A dense linear realization of ambient test functions in the adopted H¹ space,
together with its scalar representative identity, yields the full unique trace
characterization by extending the surface realization.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff

public section

namespace PaperFormalization.Internal

/-- A dense H¹ realization of ambient test functions determines a unique
continuous linear boundary trace with the full smooth agreement property. -/
theorem exists_unique_boundary_trace_of_denseRange
    (n : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (e : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤ →ₗ[ℝ]
      Sobolev.h1_subspace Ω)
    (he : ∀ φ, ((e φ).val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] φ)
    (hdense : DenseRange e) :
    let σ : Measure (EuclideanSpace ℝ (Fin n)) :=
      (MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
    ∃! T : ↥(Sobolev.h1_subspace Ω) →L[ℝ] Lp ℝ 2 σ,
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ u : ↥(Sobolev.h1_subspace Ω),
          (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f →
          (T u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ] f := by
  classical
  intro σ
  obtain ⟨b, hb, C, _hC, hbound⟩ :=
    exists_linearMap_testFunction_frontier hΩ_bounded hΩ_lipschitz
  have hnorm : ∀ φ, ‖b φ‖ ≤ C * ‖e φ‖ :=
    fun φ ↦ hbound φ (e φ) (he φ)
  let T : ↥(Sobolev.h1_subspace Ω) →L[ℝ] Lp ℝ 2 σ := b.extendOfNorm e
  have hT (φ : TestFunction
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤) :
      T (e φ) = b φ :=
    LinearMap.extendOfNorm_eq hdense ⟨C, hnorm⟩ φ
  refine ⟨T, ?_, ?_⟩
  · intro f hf hcompact u huf
    let φ : TestFunction
        (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤ :=
      ⟨f, hf, hcompact, by simp⟩
    have hscalar : (e φ).val.fst = u.val.fst :=
      Lp.ext ((he φ).trans huf.symm)
    have heu : e φ = u := injective_fst_weak_gradient_lp_pair hscalar
    have hTu : T u = b φ := by
      rw [← heu]
      exact hT φ
    rw [hTu]
    exact hb φ
  · intro S hS
    have hSb : S.toLinearMap.comp e = b := by
      apply LinearMap.ext
      intro φ
      apply Lp.ext
      exact (hS φ φ.contDiff φ.hasCompactSupport (e φ) (he φ)).trans (hb φ).symm
    exact (LinearMap.extendOfNorm_unique hdense C hnorm S hSb).symm

end PaperFormalization.Internal

end
