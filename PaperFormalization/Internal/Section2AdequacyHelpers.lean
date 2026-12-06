module

public import PaperFormalization.Frozen.Section2BoundaryTraceCharacterization
public import PaperFormalization.Internal.TraceContDiffOne
public import PaperFormalization.Internal.SmoothH1Realization

set_option autoImplicit false

public section

open MeasureTheory
open scoped ContDiff

namespace PaperFormalization.Internal.Section2Adequacy

theorem boundary_trace_has_characterization
    (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩl : PaperFormalization.Geometry.has_lipschitz_boundary Ω) :
    ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ u : ↥(PaperFormalization.Sobolev.h1_subspace Ω),
        (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f →
        (PaperFormalization.Section2.boundary_trace n hn Ω hΩb hΩl u :
          EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
            (Measure.euclideanHausdorffMeasure (n - 1) :
              Measure (EuclideanSpace ℝ (Fin n))).restrict
                (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))] f := by
  have h := PaperFormalization.Section2.boundary_trace_characterization n hn Ω hΩb hΩl
  exact (h (PaperFormalization.Section2.boundary_trace n hn Ω hΩb hΩl)).mpr rfl

theorem test_in_h1
    {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ v : ↥(PaperFormalization.Sobolev.h1_subspace Ω),
      (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] ψ ∧
      (v.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] gradient ψ := by
  obtain ⟨e, he, -⟩ :=
    PaperFormalization.Internal.exists_linearMap_testFunction_h1_subspace Ω
  let p : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤ :=
    ⟨ψ, hψ, hc, Set.subset_univ _⟩
  exact ⟨e p, (he p).1, (he p).2⟩

theorem gradient_zero_of_not_mem_tsupport
    {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ tsupport ψ) : gradient ψ x = 0 := by
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (fderiv ℝ ψ x) = 0
  rw [fderiv_of_notMem_tsupport ℝ hx]
  simp

end PaperFormalization.Internal.Section2Adequacy

end
