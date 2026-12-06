module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Geometry.Euclidean.Volume.Measure
import PaperFormalization.Internal.GlobalSmoothTraceBound
import Mathlib.Analysis.Real.Sqrt

/-!
# Surface L² realization of ambient test functions

On a bounded Lipschitz domain, ambient smooth compactly supported functions
define actual surface L² classes. Their linear realization satisfies a uniform
norm bound against every H¹ element with the same scalar representative.
-/

set_option autoImplicit false

public section

open MeasureTheory MeasureTheory.Measure

namespace PaperFormalization.Internal

/-- Ambient test functions have a linear realization in the normalized surface
L² space of a bounded Lipschitz domain. One positive constant bounds its norm by
the H¹ norm of every element represented by the same test function. -/
theorem exists_linearMap_testFunction_frontier
    {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hbounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hboundary : PaperFormalization.Geometry.has_lipschitz_boundary Ω) :
    let σ : Measure (EuclideanSpace ℝ (Fin n)) :=
      (euclideanHausdorffMeasure (n - 1)).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
    ∃ b : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        ℝ ⊤ →ₗ[ℝ] Lp ℝ 2 σ,
      (∀ φ, (b φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ] φ) ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ (φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
            ℝ ⊤) (u : PaperFormalization.Sobolev.h1_subspace Ω),
          (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] φ →
          ‖b φ‖ ≤ C * ‖u‖ := by
  classical
  let σ : Measure (EuclideanSpace ℝ (Fin n)) :=
    (euclideanHausdorffMeasure (n - 1)).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  have hmem
      (φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤) :
      MemLp (φ : EuclideanSpace ℝ (Fin n) → ℝ) 2 σ :=
    memLp_frontier_of_continuousOn hbounded hboundary φ.continuous.continuousOn 2
  let b : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
      ℝ ⊤ →ₗ[ℝ] Lp ℝ 2 σ :=
    { toFun := fun φ ↦ (hmem φ).toLp φ
      map_add' := fun φ ψ ↦ (hmem φ).toLp_add (hmem ψ)
      map_smul' := fun c φ ↦ MemLp.toLp_const_smul c (hmem φ) }
  refine ⟨b, ?_, ?_⟩
  · intro φ
    exact (hmem φ).coeFn_toLp
  · obtain ⟨C, hC, hbound⟩ := exists_pos_norm_sq_frontier_le_h1 hbounded hboundary
    refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
    intro φ u huf
    have hφ : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
      φ.contDiff.of_le (by simp)
    have hsq : ‖b φ‖ ^ 2 ≤ C * ‖u‖ ^ 2 := hbound u φ hφ huf
    apply (sq_le_sq₀ (norm_nonneg (b φ))
      (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg u))).mp
    simpa only [mul_pow, Real.sq_sqrt hC.le] using hsq

end PaperFormalization.Internal

end
