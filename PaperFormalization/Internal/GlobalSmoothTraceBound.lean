module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Internal.LipschitzBoundaryMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PaperFormalization.Internal.LocalSmoothTraceBound
import PaperFormalization.Internal.FiniteCoverIntegral
import PaperFormalization.Internal.SmoothH1Norm
import Mathlib.Topology.Compactness.Compact

/-!
# Global smooth trace bounds on bounded Lipschitz domains

A finite cover of the compact frontier combines the local smooth estimates into
one surface-energy bound whose constant is chosen before the function. The
actual surface L² class of a smooth representative then satisfies the matching
bound in terms of the inherited H¹ norm.
-/

set_option autoImplicit false

public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators Topology

namespace PaperFormalization.Internal

/-- One positive domain-dependent constant bounds the normalized frontier square
integral of every ambient `C¹` real function by its bulk function and gradient
square integrals on a bounded open set with Lipschitz boundary. -/
theorem exists_pos_integral_sq_frontier_le_bulk
    {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hbounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hboundary : PaperFormalization.Geometry.has_lipschitz_boundary Ω) :
    ∃ C : ℝ, 0 < C ∧
      ∀ F : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 F →
        (∫ z in frontier (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (F z) ^ 2 ∂(euclideanHausdorffMeasure (n - 1) :
            Measure (EuclideanSpace ℝ (Fin n)))) ≤
        C * ((∫ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), (F z) ^ 2 ∂volume) +
          (∫ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient F z‖ ^ 2 ∂volume)) := by
  classical
  let A : Set (EuclideanSpace ℝ (Fin n)) :=
    frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := euclideanHausdorffMeasure (n - 1)
  have hcompact : IsCompact A :=
    hbounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose ρ hρ C hC hlocal using fun y : A ↦
    exists_pos_local_integral_sq_frontier_le_bulk hbounded hboundary y.property
  let P : A → Set (EuclideanSpace ℝ (Fin n)) :=
    fun y ↦ A ∩ Metric.ball (y : EuclideanSpace ℝ (Fin n)) (ρ y)
  have hnhds (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ A) :
      P ⟨y, hy⟩ ∈ 𝓝[A] y :=
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds y (hρ ⟨y, hy⟩))
  obtain ⟨I, hcover⟩ := hcompact.elim_nhdsWithin_subcover' (fun y hy ↦ P ⟨y, hy⟩) hnhds
  have hsum : 0 ≤ ∑ i ∈ I, C i := Finset.sum_nonneg fun i _ ↦ (hC i).le
  refine ⟨(∑ i ∈ I, C i) + 1, add_pos_of_nonneg_of_pos hsum zero_lt_one, ?_⟩
  intro F hF
  let B : ℝ :=
    (∫ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), (F z) ^ 2 ∂volume) +
      (∫ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient F z‖ ^ 2 ∂volume)
  have hfrontier : IntegrableOn (fun z ↦ (F z) ^ 2) A μ :=
    memLp_one_iff_integrable.mp
      (memLp_frontier_of_continuousOn hbounded hboundary (hF.continuous.pow 2).continuousOn 1)
  have hbound : (∫ z in A, (F z) ^ 2 ∂μ) ≤ (∑ i ∈ I, C i) * B :=
    setIntegral_le_sum_mul_of_subset_biUnion μ I P hcover
      (fun _ _ ↦ hfrontier.mono_set Set.inter_subset_left)
      (fun _ _ ↦ Filter.Eventually.of_forall fun z ↦ sq_nonneg (F z))
      (fun i _ ↦ hlocal i F hF)
  have hB : 0 ≤ B := add_nonneg
    (integral_nonneg fun z ↦ sq_nonneg (F z))
    (integral_nonneg fun z ↦ sq_nonneg ‖gradient F z‖)
  exact hbound.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB)

/-- The actual surface L² class of every ambient `C¹` representative of an H¹
element satisfies one positive bound by that element's squared H¹ norm. -/
theorem exists_pos_norm_sq_frontier_le_h1
    {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hbounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hboundary : PaperFormalization.Geometry.has_lipschitz_boundary Ω) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : PaperFormalization.Sobolev.h1_subspace Ω)
        (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ 1 f),
        (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f →
        ‖(memLp_frontier_of_continuousOn hbounded hboundary
          hf.continuous.continuousOn 2).toLp f‖ ^ 2 ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_pos_integral_sq_frontier_le_bulk hbounded hboundary
  refine ⟨C, hC, ?_⟩
  intro u f hf huf
  let μ : Measure (EuclideanSpace ℝ (Fin n)) :=
    (euclideanHausdorffMeasure (n - 1)).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  have hsurf : MemLp f 2 μ :=
    memLp_frontier_of_continuousOn hbounded hboundary hf.continuous.continuousOn 2
  have hnorm : ‖hsurf.toLp f‖ ^ 2 = ∫ z, (f z) ^ 2 ∂μ := by
    calc
      ‖hsurf.toLp f‖ ^ 2 = inner ℝ (hsurf.toLp f) (hsurf.toLp f) :=
        (real_inner_self_eq_norm_sq _).symm
      _ = ∫ z, (hsurf.toLp f z) ^ 2 ∂μ := by
        rw [L2.inner_def]
        simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      _ = ∫ z, (f z) ^ 2 ∂μ :=
        integral_congr_ae (hsurf.coeFn_toLp.fun_comp (fun r : ℝ ↦ r ^ 2))
  change ‖hsurf.toLp f‖ ^ 2 ≤ C * ‖u‖ ^ 2
  rw [hnorm, norm_sq_h1_eq_integrals_of_contDiff u hf huf]
  exact hbound f hf

end PaperFormalization.Internal

end
