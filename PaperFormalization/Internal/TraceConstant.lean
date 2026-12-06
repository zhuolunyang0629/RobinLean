module

public import PaperFormalization.Internal.CompactSmoothCutoff
public import PaperFormalization.Internal.SmoothH1Realization
public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Geometry.Euclidean.Volume.Measure

set_option autoImplicit false

public section

open MeasureTheory
open scoped ContDiff Topology

namespace PaperFormalization.Internal



theorem boundary_trace_ae_eq_const
    {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (T : ↥(PaperFormalization.Sobolev.h1_subspace Ω) →L[ℝ]
      Lp ℝ 2 ((MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (hT : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ u : ↥(PaperFormalization.Sobolev.h1_subspace Ω),
        (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f →
        (T u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))] f)
    (c : ℝ) (u : ↥(PaperFormalization.Sobolev.h1_subspace Ω))
    (hu : (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun _ ↦ c) :
    (T u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))] fun _ ↦ c := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := closure (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hK : IsCompact K := by
    simpa only [K] using hΩ_bounded.isCompact_closure
  obtain ⟨χ, hχsmooth, hχcompact, _, hχone, _, _⟩ :=
    PaperFormalization.Internal.exists_contDiff_compact_cutoff_of_isCompact hK
      (U := ⊤) (Set.subset_univ K)
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x => c • χ x
  have hf : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun x => c • χ x)
    exact ContDiff.const_smul c hχsmooth
  have hfc : HasCompactSupport f := by
    change HasCompactSupport ((fun _ : EuclideanSpace ℝ (Fin n) => c) • χ)
    exact hχcompact.smul_left
  have hfone (x : EuclideanSpace ℝ (Fin n))
      (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) : f x = c := by
    have hone := (hχone.filter_mono (nhds_le_nhdsSet (subset_closure hx))).self_of_nhds
    simp [f, hone]
  have hfone_frontier (x : EuclideanSpace ℝ (Fin n))
      (hx : x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) : f x = c := by
    have hone := (hχone.filter_mono (nhds_le_nhdsSet (frontier_subset_closure hx))).self_of_nhds
    simp [f, hone]
  have hscalar : (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f := by
    have hfcst : f =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] fun _ => c := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      exact hfone x hx
    exact hu.trans hfcst.symm
  have hfront : f =ᵐ[(MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))]
      fun _ => c := by
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    exact hfone_frontier x hx
  exact (hT f hf hfc u hscalar).trans hfront



theorem exists_h1_subspace_const
    {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (c : ℝ) :
    ∃ u : ↥(PaperFormalization.Sobolev.h1_subspace Ω),
      (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] (fun _ ↦ c) ∧
      (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := closure (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hK : IsCompact K := by
    simpa only [K] using hΩ_bounded.isCompact_closure
  obtain ⟨χ, hχsmooth, hχcompact, _, hχone, _, _⟩ :=
    PaperFormalization.Internal.exists_contDiff_compact_cutoff_of_isCompact hK
      (U := ⊤) (Set.subset_univ K)
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x => c • χ x
  have hf : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun x => c • χ x)
    exact ContDiff.const_smul c hχsmooth
  have hfc : HasCompactSupport f := by
    change HasCompactSupport ((fun _ : EuclideanSpace ℝ (Fin n) => c) • χ)
    exact hχcompact.smul_left
  have hfone (x : EuclideanSpace ℝ (Fin n))
      (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) : f x = c := by
    have hone := (hχone.filter_mono (nhds_le_nhdsSet (subset_closure hx))).self_of_nhds
    simp [f, hone]
  have hgrad (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ K) : gradient f x = 0 := by
    have heq : f =ᶠ[𝓝 x] (fun _ => c) := by
      filter_upwards [hχone.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp [f, hy]
    rw [heq.gradient_eq, gradient_fun_const]
  have hscalar : f =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] fun _ => c := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hfone x hx
  have hgradient : gradient f =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      (fun _ => 0) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hgrad x (subset_closure hx)
  let φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤ :=
    ⟨f, hf, hfc, Set.subset_univ _⟩
  exact (PaperFormalization.Internal.exists_linearMap_testFunction_h1_subspace Ω).elim
    fun e he => ⟨e φ, (he.1 φ).1.trans hscalar, (he.1 φ).2.trans hgradient⟩


end PaperFormalization.Internal

end
