module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Sets.Opens
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Smooth compact cutoffs around compact sets

Every compact subset of a Euclidean open set has a smooth cutoff supported
inside that open set, equal to one near the whole compact set, and taking
values in the unit interval. Its gradient vanishes on the compact set because
the cutoff is locally constant there.
-/

set_option autoImplicit false

public section

open scoped Topology Manifold ContDiff

namespace PaperFormalization.Internal

/-- A compact subset of a Euclidean open set admits a smooth compactly supported
cutoff inside that open set, equal to one nearby and with zero gradient on the set. -/
theorem exists_contDiff_compact_cutoff_of_isCompact
    {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hKU : K ⊆ (U : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ (U : Set (EuclideanSpace ℝ (Fin d))) ∧
      (χ =ᶠ[𝓝ˢ K] (fun _ ↦ (1 : ℝ))) ∧
      (∀ x, χ x ∈ Set.Icc 0 1) ∧ (∀ x ∈ K, gradient χ x = 0) := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK U.isOpen hKU
  have hdisjoint : Disjoint (interior L)ᶜ K :=
    Set.disjoint_left.mpr fun _ hxL hxK ↦ hxL (hKL hxK)
  obtain ⟨χ, hχzero, hχone, hχrange⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed
      (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) isOpen_interior.isClosed_compl
      hK.isClosed hdisjoint (n := ⊤)
  have hχsupport : tsupport (χ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ interior L := by
    intro x hx
    by_contra hxL
    have hz : (χ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] 0 :=
      hχzero.filter_mono (nhds_le_nhdsSet hxL)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx
  have hχcompact : HasCompactSupport (χ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    hL.of_isClosed_subset (isClosed_tsupport _) (hχsupport.trans interior_subset)
  refine ⟨(χ : EuclideanSpace ℝ (Fin d) → ℝ), χ.contMDiff.contDiff, hχcompact,
    hχsupport.trans (interior_subset.trans hLU), hχone, hχrange, ?_⟩
  intro x hx
  have hone : (χ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) :=
    hχone.filter_mono (nhds_le_nhdsSet hx)
  rw [hone.gradient_eq, gradient_fun_const]

end PaperFormalization.Internal

end
