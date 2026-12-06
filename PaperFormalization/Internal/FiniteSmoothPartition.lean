module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Finite smooth partitions subordinate to bounded open covers

A finite bounded open cover of a compact Euclidean set admits a smooth
partition with compact supports inside the prescribed open sets. Its sum is
one on the compact set, so the sum of its gradients is zero on the interior.
-/

set_option autoImplicit false

public section

open scoped BigOperators Topology Manifold ContDiff

namespace PaperFormalization.Internal

/-- A finite bounded open cover of a compact Euclidean set admits a smooth
compactly supported partition subordinate to that same cover, whose gradients
sum to zero on the interior of the compact set. -/
theorem exists_finite_contDiff_partition_of_isCompact
    {d : ℕ} {ι : Type} [Fintype ι]
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K)
    (U : ι → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hbounded : ∀ i, Bornology.IsBounded (U i : Set (EuclideanSpace ℝ (Fin d))))
    (hcover : K ⊆ ⋃ i, (U i : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ χ : ι → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ i, ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧
        tsupport (χ i) ⊆ (U i : Set (EuclideanSpace ℝ (Fin d))) ∧
        ∀ x, χ i x ∈ Set.Icc 0 1) ∧
      (∀ x ∈ K, ∑ i, χ i x = 1) ∧
      (∀ x ∈ interior K, ∑ i, gradient (χ i) x = 0) := by
  classical
  obtain ⟨p, hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) hK.isClosed
    (fun i ↦ (U i : Set (EuclideanSpace ℝ (Fin d))))
    (fun i ↦ (U i).isOpen) hcover
  let χ : ι → EuclideanSpace ℝ (Fin d) → ℝ := fun i ↦ p i
  have hχ (i : ι) : ContDiff ℝ ∞ (χ i) := (p i).contMDiff.contDiff
  have hsum : ∀ x ∈ K, ∑ i, χ i x = 1 := by
    intro x hx
    simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one hx
  refine ⟨χ, ?_, hsum, ?_⟩
  · intro i
    refine ⟨hχ i, ?_, hp i, fun x ↦ ⟨p.nonneg i x, p.le_one i x⟩⟩
    exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      ((hbounded i).subset (hp i))
  · intro x hx
    have hone : (fun y ↦ ∑ i, χ i y) =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds hx)
        (fun y hy ↦ hsum y (interior_subset hy))
    have hderiv : fderiv ℝ (fun y ↦ ∑ i, χ i y) x =
        ∑ i, fderiv ℝ (χ i) x :=
      fderiv_fun_sum (fun i _ ↦ (contDiff_infty.mp (hχ i) 1).differentiable_one x)
    have hgradient : gradient (fun y ↦ ∑ i, χ i y) x =
        ∑ i, gradient (χ i) x := by
      unfold gradient
      rw [hderiv, map_sum]
    rw [← hgradient, hone.gradient_eq, gradient_fun_const]

end PaperFormalization.Internal

end
