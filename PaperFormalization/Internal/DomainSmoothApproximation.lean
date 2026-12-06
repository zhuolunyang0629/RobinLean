module

public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import PaperFormalization.Internal.FiniteInwardCover
import PaperFormalization.Internal.FiniteSmoothPartition
import PaperFormalization.Internal.H1InteriorCutoff
import PaperFormalization.Internal.LocalizedSmoothApproximation
import PaperFormalization.Internal.NeighborhoodSmoothApproximation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Smooth compact approximation of a weak H¹ pair on a Lipschitz domain

A finite smooth partition localizes the scalar and weak-gradient representatives
into an interior piece and finitely many inward-shift pieces. Their actual
smooth compact approximants are summed, and both reconstruction identities
give simultaneous restricted L² approximation of the original pair.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev
open scoped ContDiff BigOperators

namespace PaperFormalization.Internal

/-- On a bounded open set with the adopted Lipschitz boundary predicate, every
square-integrable weak-gradient pair admits ambient smooth compact approximation
of both components in the actual restricted real L² seminorm. -/
theorem exists_contDiff_compact_approx_of_has_lipschitz_boundary
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hboundary : PaperFormalization.Geometry.has_lipschitz_boundary Ω)
    (hfg : has_weak_gradient_on Ω f g)
    (hf : MemLp f 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : MemLp g 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      MemLp F 2 volume ∧ MemLp (gradient F) 2 volume ∧
      (eLpNorm (fun z ↦ F z - f z) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal < δ ∧
      (eLpNorm (fun z ↦ gradient F z - g z) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal < δ := by
  classical
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  obtain ⟨m, a, v, ρ, η, hpatch, hcover⟩ :=
    exists_finite_inward_boundary_cover hΩ hboundary
  let U : Option (Fin m) → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))
    | none => Ω
    | some i => ⟨Metric.ball (a i) (ρ i / 2), Metric.isOpen_ball⟩
  have hUbounded (i : Option (Fin m)) :
      Bornology.IsBounded (U i : Set (EuclideanSpace ℝ (Fin d))) := by
    cases i with
    | none => exact hΩ
    | some i => exact Metric.isBounded_ball
  have hUcover : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ⋃ i, (U i : Set (EuclideanSpace ℝ (Fin d))) := by
    intro z hz
    rcases hcover hz with hzΩ | hzball
    · exact Set.mem_iUnion.mpr ⟨none, hzΩ⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hzball
      exact Set.mem_iUnion.mpr ⟨some i, hi⟩
  obtain ⟨χ, hχ, hχsum, hχgrad_sum⟩ :=
    exists_finite_contDiff_partition_of_isCompact hΩ.isCompact_closure U hUbounded hUcover
  let p : Option (Fin m) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i z ↦ χ i z * f z
  let q : Option (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun i z ↦ χ i z • g z + f z • gradient (χ i) z
  have hgrad_cont (i : Option (Fin m)) : Continuous (gradient (χ i)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (((hχ i).1.of_le (by simp) : ContDiff ℝ 1 (χ i)).continuous_fderiv one_ne_zero)
  have hgrad_compact (i : Option (Fin m)) : HasCompactSupport (gradient (χ i)) :=
    ((hχ i).2.1.fderiv ℝ).comp_left
      (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)
  have hgrad_support (i : Option (Fin m)) : tsupport (gradient (χ i)) ⊆ tsupport (χ i) := by
    change tsupport
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ (χ i)) ⊆
        tsupport (χ i)
    exact (tsupport_comp_subset
      (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)
      (fderiv ℝ (χ i))).trans (tsupport_fderiv_subset ℝ)
  have hχtop (i : Option (Fin m)) : MemLp (χ i) ⊤ μ :=
    (hχ i).1.continuous.memLp_top_of_hasCompactSupport (hχ i).2.1 μ
  have hgradtop (i : Option (Fin m)) : MemLp (gradient (χ i)) ⊤ μ :=
    (hgrad_cont i).memLp_top_of_hasCompactSupport (hgrad_compact i) μ
  have hp (i : Option (Fin m)) : MemLp (p i) 2 μ := (hχtop i).mul hf
  have hq (i : Option (Fin m)) : MemLp (q i) 2 μ :=
    ((hχtop i).smul hg).add (hf.smul (hgradtop i))
  have hΩinterior : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      interior (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    Ω.isOpen.subset_interior_iff.mpr subset_closure
  have hpsum (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ Ω) : ∑ i, p i z = f z := by
    change (∑ i, χ i z * f z) = f z
    rw [← Finset.sum_mul, hχsum z (subset_closure hz), one_mul]
  have hqsum (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ Ω) : ∑ i, q i z = g z := by
    change (∑ i, (χ i z • g z + f z • gradient (χ i) z)) = g z
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum,
      hχsum z (subset_closure hz), hχgrad_sum z (hΩinterior hz),
      one_smul, smul_zero, add_zero]
  let N : ℕ := Fintype.card (Option (Fin m))
  let ε : ℝ := δ / ((N : ℝ) + 1)
  have hden : 0 < (N : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) zero_lt_one
  have hε : 0 < ε := div_pos hδ hden
  have hcancel : ε * ((N : ℝ) + 1) = δ := div_mul_cancel₀ δ hden.ne'
  have hbudget : (N : ℝ) * ε < δ := by
    calc
      (N : ℝ) * ε < (N : ℝ) * ε + ε := lt_add_of_pos_right _ hε
      _ = ε * ((N : ℝ) + 1) := by rw [mul_add, mul_one, mul_comm ε (N : ℝ)]
      _ = δ := hcancel
  have hpieces (i : Option (Fin m)) :
      ∃ A : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
        MemLp A 2 volume ∧ MemLp (gradient A) 2 volume ∧
        (eLpNorm (fun z ↦ A z - p i z) 2 μ).toReal < ε ∧
        (eLpNorm (fun z ↦ gradient A z - q i z) 2 μ).toReal < ε := by
    cases i with
    | none =>
      have hs : tsupport (χ none) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
        (hχ none).2.2.1
      have hzero (z : EuclideanSpace ℝ (Fin d)) (hz : z ∉ Ω) :
          p none z = 0 ∧ q none z = 0 := by
        have hzχ : z ∉ tsupport (χ none) := fun h ↦ hz (hs h)
        have hχz : χ none z = 0 := image_eq_zero_of_notMem_tsupport hzχ
        have hgradz : gradient (χ none) z = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h ↦ hzχ (hgrad_support none h))
        constructor
        · simp only [p, hχz, zero_mul]
        · simp only [q, hχz, hgradz, zero_smul, smul_zero, add_zero]
      have hpindicator :
          (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator (p none) = p none := by
        funext z
        by_cases hz : z ∈ Ω
        · exact Set.indicator_of_mem hz _
        · rw [Set.indicator_of_notMem hz, (hzero z hz).1]
      have hqindicator :
          (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator (q none) = q none := by
        funext z
        by_cases hz : z ∈ Ω
        · exact Set.indicator_of_mem hz _
        · rw [Set.indicator_of_notMem hz, (hzero z hz).2]
      have hpglobal : MemLp (p none) 2 volume := by
        rw [← hpindicator]
        exact (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr
          (hp none)
      have hqglobal : MemLp (q none) 2 volume := by
        rw [← hqindicator]
        exact (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr
          (hq none)
      have hpqglobal : has_weak_gradient_on
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (p none) (q none) :=
        has_weak_gradient_on_univ_mul_contDiff_of_tsupport_subset hfg
          (hχ none).1 (hχ none).2.1 hs
      exact exists_contDiff_compact_approx_of_weak_gradient_neighborhood
        (Ω := Ω) (V := ⊤) hΩ (Set.subset_univ _) hpglobal hqglobal hpqglobal hε
    | some i =>
      exact exists_contDiff_compact_approx_of_local_inward_shift (v i) hΩ hfg hf hg
        (hχ (some i)).1 (hχ (some i)).2.2.1
        (hpatch i).2.2.1 (hpatch i).2.2.2.1 (hpatch i).2.1
        (hpatch i).2.2.2.2 hε
  choose A hAdiff hAcompact hA hGA hAp hAq using hpieces
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∑ i, A i z
  have hFdiff : ContDiff ℝ ∞ F := ContDiff.sum (fun i _ ↦ hAdiff i)
  have hFcompact : HasCompactSupport F := by
    simpa only [F, ← Finset.sum_apply] using
      (HasCompactSupport.finset_sum (s := Finset.univ) (fun i _ ↦ hAcompact i))
  have hFgradient : gradient F = fun z ↦ ∑ i, gradient (A i) z := by
    funext z
    have hderiv : fderiv ℝ F z = ∑ i, fderiv ℝ (A i) z :=
      fderiv_fun_sum (fun i _ ↦ (contDiff_infty.mp (hAdiff i) 1).differentiable_one z)
    unfold gradient
    rw [hderiv, map_sum]
  have hF : MemLp F 2 volume := memLp_finsetSum _ (fun i _ ↦ hA i)
  have hGF : MemLp (gradient F) 2 volume := by
    rw [hFgradient]
    exact memLp_finsetSum _ (fun i _ ↦ hGA i)
  have hscalar_ae : (fun z ↦ F z - f z) =ᵐ[μ]
      (∑ i, fun z ↦ A i z - p i z) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    change (∑ i, A i z) - f z = (∑ i, fun z ↦ A i z - p i z) z
    rw [Finset.sum_apply, Finset.sum_sub_distrib, hpsum z hz]
  have hvector_ae : (fun z ↦ gradient F z - g z) =ᵐ[μ]
      (∑ i, fun z ↦ gradient (A i) z - q i z) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    rw [congrFun hFgradient z, Finset.sum_apply, Finset.sum_sub_distrib, hqsum z hz]
  have hsum_error {E : Type} [NormedAddCommGroup E]
      (u : Option (Fin m) → EuclideanSpace ℝ (Fin d) → E)
      (hu : ∀ i, MemLp (u i) 2 μ)
      (huε : ∀ i, (eLpNorm (u i) 2 μ).toReal < ε) :
      (eLpNorm (∑ i, u i) 2 μ).toReal < δ := by
    calc
      (eLpNorm (∑ i, u i) 2 μ).toReal ≤ ∑ i, (eLpNorm (u i) 2 μ).toReal :=
        lpNorm_sum_le (fun i _ ↦ hu i) one_le_two
      _ ≤ ∑ _i : Option (Fin m), ε := Finset.sum_le_sum (fun i _ ↦ (huε i).le)
      _ = (N : ℝ) * ε := by simp [N]
      _ < δ := hbudget
  refine ⟨F, hFdiff, hFcompact, hF, hGF, ?_, ?_⟩
  · rw [eLpNorm_congr_ae hscalar_ae]
    exact hsum_error (E := ℝ) (fun i z ↦ A i z - p i z)
      (fun i ↦ ((hA i).restrict _).sub (hp i)) hAp
  · rw [eLpNorm_congr_ae hvector_ae]
    exact hsum_error (E := EuclideanSpace ℝ (Fin d))
      (fun i z ↦ gradient (A i) z - q i z)
      (fun i ↦ ((hGA i).restrict _).sub (hq i)) hAq

end PaperFormalization.Internal

end
