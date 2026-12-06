module

public import PaperFormalization.Internal.RellichChainLocalization
public import PaperFormalization.Internal.RellichChainSmoothing
import PaperFormalization.Internal.RestrictedL2TotallyBounded
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Exact implications in the Rellich compactness chain

The localization and smoothing implications are re-exported first. The final
steps give total boundedness and scalar L² subsequence extraction. Each input
route proposition is written literally, at the same dimension and domain.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization Filter
open scoped Topology ContDiff NNReal

namespace PaperFormalization.Internal

/-- Uniform smooth approximation implies total boundedness of the image of the unit ball. -/
theorem rellich_r14_of_r11
    (d : ℕ) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hR11 :
      let E := EuclideanSpace ℝ (Fin d)
      let μ := volume.restrict (W : Set E)
      let H := Sobolev.h1_subspace W
      Bornology.IsBounded (W : Set E) → Geometry.has_lipschitz_boundary W →
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∃ L : ℝ≥0,
        ∀ u : H, ‖u‖ ≤ 1 → ∃ f : E → ℝ,
          ContDiff ℝ ∞ f ∧ (∀ x, |f x| ≤ M) ∧ LipschitzWith L f ∧
          (eLpNorm (fun x ↦ f x - u.val.fst x) 2 μ).toReal ≤ ε) :
      let E := EuclideanSpace ℝ (Fin d)
      let μ := volume.restrict (W : Set E)
      let H := Sobolev.h1_subspace W
      Bornology.IsBounded (W : Set E) → Geometry.has_lipschitz_boundary W →
      TotallyBounded ((fun u : H ↦ u.val.fst) '' Metric.closedBall (0 : H) 1) := by
  intro E μ H hW hLip
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hW.measure_lt_top.ne
  apply totally_bounded_of_totally_bounded_approximations (Lp ℝ 2 μ)
  intro ε hε
  obtain ⟨M, hM, L, happ⟩ := hR11 hW hLip ε hε
  refine ⟨{v : Lp ℝ 2 μ | ∃ f : E → ℝ,
      (∀ x, |f x| ≤ M) ∧ LipschitzWith L f ∧ (v : E → ℝ) =ᵐ[μ] f},
      totally_bounded_restricted_l2_of_uniform_bound_lipschitz W hW M L, ?_⟩
  intro x hx
  exact hx.elim fun u hu ↦ by
    have hu1 : ‖u‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu.1
    exact (happ u hu1).elim fun f hf ↦ by
      have hmem : MemLp f 2 μ := MemLp.of_bound hf.1.continuous.aestronglyMeasurable M
        (Filter.Eventually.of_forall (fun z ↦ by simpa only [Real.norm_eq_abs] using hf.2.1 z))
      refine ⟨hmem.toLp f, ⟨f, hf.2.1, hf.2.2.1, hmem.coeFn_toLp⟩, ?_⟩
      rw [← hu.2, dist_comm, Lp.dist_def]
      exact (congrArg ENNReal.toReal
        (eLpNorm_congr_ae (hmem.coeFn_toLp.sub (Filter.EventuallyEq.rfl
          (f := fun z ↦ u.val.fst z))))).trans_le hf.2.2.2

/-- Total boundedness implies that every bounded sequence has an `L²`-convergent subsequence. -/
theorem rellich_r15_of_r14
    (d : ℕ) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hR14 :
      let E := EuclideanSpace ℝ (Fin d)
      let μ := volume.restrict (W : Set E)
      let H := Sobolev.h1_subspace W
      Bornology.IsBounded (W : Set E) → Geometry.has_lipschitz_boundary W →
      TotallyBounded ((fun u : H ↦ u.val.fst) '' Metric.closedBall (0 : H) 1)) :
      let E := EuclideanSpace ℝ (Fin d)
      let μ := volume.restrict (W : Set E)
      let H := Sobolev.h1_subspace W
      Bornology.IsBounded (W : Set E) → Geometry.has_lipschitz_boundary W →
      ∀ u : ℕ → H, Bornology.IsBounded (Set.range u) →
        ∃ v : Lp ℝ 2 μ, ∃ s : ℕ → ℕ, StrictMono s ∧
          Tendsto (fun j ↦ (u (s j)).val.fst) atTop (𝓝 v) := by
  intro E μ H hW hLip u hu
  let J : H →L[ℝ] Lp ℝ 2 μ :=
    (WithLp.fstL 2 ℝ (Lp ℝ 2 μ) (Lp E 2 μ)).comp
      (Sobolev.h1_subspace W).toSubmodule.subtypeL
  have hJ : IsCompactOperator J :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall
      (J : H →ₗ[ℝ] Lp ℝ 2 μ) zero_lt_one).mpr
        ((hR14 hW hLip).closure.isCompact_of_isClosed isClosed_closure)
  have hcompact : IsCompact (closure ((J : H → Lp ℝ 2 μ) '' Set.range u)) :=
    hJ.isCompact_closure_image_of_bounded (f := J.toLinearMap) hu
  exact (hcompact.tendsto_subseq (x := fun n ↦ J (u n)) (fun n ↦
    subset_closure (Set.mem_image_of_mem J (Set.mem_range_self n)))).elim fun v hv ↦
      ⟨v, hv.2⟩

end PaperFormalization.Internal

end
