module

public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Sets.Opens
public import PaperFormalization.Internal.LocalizationPiecesShift
import PaperFormalization.Internal.H1InteriorCutoff
import PaperFormalization.Internal.LocalizationUniform
import PaperFormalization.Internal.WeakGradientLinear
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Independent localization pieces

This module proves the interior cutoff pair bound and finite-sum assembly
bounds used to combine local Rellich estimates.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev
open scoped ContDiff BigOperators NNReal

namespace PaperFormalization.Internal

private theorem localization_pieces_has_weak_gradient_on_finset_sum
    {d : ℕ} {ι : Type} [DecidableEq ι]
    {F : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {G : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, has_weak_gradient_on (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (F i) (G i)) (s : Finset ι) :
    has_weak_gradient_on (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ ∑ i ∈ s, F i x) (fun x ↦ ∑ i ∈ s, G i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (has_weak_gradient_on_zero
        (Ω := (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))))
  | @insert i s hi ih =>
      have hF : (fun x ↦ ∑ j ∈ insert i s, F j x) =
          (fun x ↦ F i x + ∑ j ∈ s, F j x) := by
        funext x
        simp [Finset.sum_insert, hi]
      have hG : (fun x ↦ ∑ j ∈ insert i s, G j x) =
          (fun x ↦ G i x + ∑ j ∈ s, G j x) := by
        funext x
        simp [Finset.sum_insert, hi]
      rw [hF, hG]
      exact has_weak_gradient_on_add (h i) ih

/-- An interior cutoff gives a whole-space weak-gradient pair with a uniform
norm bound chosen independently of the H¹ input. -/
theorem localization_pieces_interior_cutoff_pair_bound
    {d : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    ∀ χ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    tsupport χ ⊆ (W : Set (EuclideanSpace ℝ (Fin d))) →
    ∃ C : ℝ, 0 < C ∧ ∀ u : h1_subspace W,
      let F : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ χ z * u.val.fst z
      let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
        fun z ↦ χ z • u.val.snd z + u.val.fst z • gradient χ z
      MemLp F 2 volume ∧ MemLp G 2 volume ∧
      has_weak_gradient_on (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) F G ∧
      (eLpNorm F 2 volume).toReal + (eLpNorm G 2 volume).toReal ≤ C * ‖u‖ := by
  intro χ hχ hcχ hsχ
  obtain ⟨C, hC, hmul⟩ := localization_uniform_cutoff_multiplier_bound W χ hχ hcχ
  refine ⟨C, hC, ?_⟩
  intro u
  let μ := volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))
  let p : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ χ z * u.val.fst z
  let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ χ z • u.val.snd z + u.val.fst z • gradient χ z
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ χ z * u.val.fst z
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ χ z • u.val.snd z + u.val.fst z • gradient χ z
  change MemLp F 2 volume ∧ MemLp G 2 volume ∧
    has_weak_gradient_on (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) F G ∧
    (eLpNorm F 2 volume).toReal + (eLpNorm G 2 volume).toReal ≤ C * ‖u‖
  have hχtop : MemLp χ ⊤ μ := hχ.continuous.memLp_top_of_hasCompactSupport hcχ μ
  have hgrad_cont : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      ((hχ.of_le (by simp)).continuous_fderiv one_ne_zero)
  have hgrad_compact : HasCompactSupport (gradient χ) :=
    (hcχ.fderiv ℝ).comp_left
      (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)
  have hgradtop : MemLp (gradient χ) ⊤ μ :=
    hgrad_cont.memLp_top_of_hasCompactSupport hgrad_compact μ
  have hp : MemLp p 2 μ := hχtop.mul (Lp.memLp u.val.fst)
  have hq : MemLp q 2 μ := (hχtop.smul (Lp.memLp u.val.snd)).add
    ((Lp.memLp u.val.fst).smul hgradtop)
  have hgrad_support : tsupport (gradient χ) ⊆ tsupport χ := by
    change tsupport
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ χ) ⊆
        tsupport χ
    exact (tsupport_comp_subset
      (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)
      (fderiv ℝ χ)).trans (tsupport_fderiv_subset ℝ)
  have hF_eq : F = (W : Set (EuclideanSpace ℝ (Fin d))).indicator p := by
    funext z
    by_cases hz : z ∈ (W : Set (EuclideanSpace ℝ (Fin d)))
    · simp [F, p, hz]
    · have hχz : χ z = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hsχ h))
      simp [F, p, hz, hχz]
  have hG_eq : G = (W : Set (EuclideanSpace ℝ (Fin d))).indicator q := by
    funext z
    by_cases hz : z ∈ (W : Set (EuclideanSpace ℝ (Fin d)))
    · simp [G, q, hz]
    · have hχz : χ z = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hsχ h))
      have hgradz : gradient χ z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hsχ (hgrad_support h)))
      simp [G, q, hz, hχz, hgradz]
  have hp0 : MemLp ((W : Set (EuclideanSpace ℝ (Fin d))).indicator p) 2 volume :=
    (memLp_indicator_iff_restrict W.isOpen.measurableSet.nullMeasurableSet).mpr hp
  have hq0 : MemLp ((W : Set (EuclideanSpace ℝ (Fin d))).indicator q) 2 volume :=
    (memLp_indicator_iff_restrict W.isOpen.measurableSet.nullMeasurableSet).mpr hq
  have hF : MemLp F 2 volume := hF_eq ▸ hp0
  have hG : MemLp G 2 volume := hG_eq ▸ hq0
  have hFG : has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) F G := by
    simpa only [F, G] using
      has_weak_gradient_on_univ_mul_contDiff_of_tsupport_subset
        u.property hχ hcχ hsχ
  have hFnorm : eLpNorm F 2 volume = eLpNorm p 2 μ := by
    rw [hF_eq]
    exact eLpNorm_indicator_eq_eLpNorm_restrict W.isOpen.measurableSet.nullMeasurableSet
  have hGnorm : eLpNorm G 2 volume = eLpNorm q 2 μ := by
    rw [hG_eq]
    exact eLpNorm_indicator_eq_eLpNorm_restrict W.isOpen.measurableSet.nullMeasurableSet
  refine ⟨hF, hG, hFG, ?_⟩
  rw [hFnorm, hGnorm]
  exact hmul u

/-- Finite sums of global weak-gradient pairs obey L² triangle bounds, and
their scalar errors obey the triangle bound on the restricted domain. -/
theorem localization_pieces_finite_sum_bounds
    {d : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    ∀ (ι : Type) [Fintype ι] (F : ι → EuclideanSpace ℝ (Fin d) → ℝ)
      (G : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (p : ι → EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ i, MemLp (F i) 2 volume) → (∀ i, MemLp (G i) 2 volume) →
    (∀ i, MemLp (p i) 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))))) →
    (∀ i, has_weak_gradient_on (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (F i) (G i)) →
    has_weak_gradient_on (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ ∑ i, F i x) (fun x ↦ ∑ i, G i x) ∧
    (eLpNorm (fun x ↦ ∑ i, F i x) 2 volume).toReal +
      (eLpNorm (fun x ↦ ∑ i, G i x) 2 volume).toReal ≤
        ∑ i, ((eLpNorm (F i) 2 volume).toReal + (eLpNorm (G i) 2 volume).toReal) ∧
    (eLpNorm (fun x ↦ ∑ i, (F i x - p i x)) 2
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        ∑ i, (eLpNorm (fun x ↦ F i x - p i x) 2
          (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))))).toReal := by
  intro ι _ F G p hF hG hp hweak
  classical
  let μ := volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))
  have hweakSum := localization_pieces_has_weak_gradient_on_finset_sum hweak Finset.univ
  have hFsum : lpNorm (fun x ↦ ∑ i, F i x) 2 volume ≤ ∑ i, lpNorm (F i) 2 volume := by
    have hsum : (fun x ↦ ∑ i, F i x) = ∑ i, F i := by
      funext x
      simp only [Finset.sum_apply]
    rw [hsum]
    exact lpNorm_sum_le (fun i _ ↦ hF i) one_le_two
  have hGsum : lpNorm (fun x ↦ ∑ i, G i x) 2 volume ≤ ∑ i, lpNorm (G i) 2 volume := by
    have hsum : (fun x ↦ ∑ i, G i x) = ∑ i, G i := by
      funext x
      simp only [Finset.sum_apply]
    rw [hsum]
    exact lpNorm_sum_le (fun i _ ↦ hG i) one_le_two
  have hFGnorm :
      (eLpNorm (fun x ↦ ∑ i, F i x) 2 volume).toReal +
        (eLpNorm (fun x ↦ ∑ i, G i x) 2 volume).toReal ≤
          ∑ i, ((eLpNorm (F i) 2 volume).toReal + (eLpNorm (G i) 2 volume).toReal) := by
    change lpNorm (fun x ↦ ∑ i, F i x) 2 volume +
      lpNorm (fun x ↦ ∑ i, G i x) 2 volume ≤ _
    calc
      lpNorm (fun x ↦ ∑ i, F i x) 2 volume +
          lpNorm (fun x ↦ ∑ i, G i x) 2 volume ≤
            (∑ i, lpNorm (F i) 2 volume) + (∑ i, lpNorm (G i) 2 volume) :=
        add_le_add hFsum hGsum
      _ = ∑ i, (lpNorm (F i) 2 volume + lpNorm (G i) 2 volume) := by
        rw [Finset.sum_add_distrib]
  let H : ι → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ F i x - p i x
  have hErrMem (i : ι) : MemLp (H i) 2 μ := by
    have hFiμ : MemLp (F i) 2 μ := by
      rw [memLp_iff]
      exact (eLpNorm_mono_measure (F i) Measure.restrict_le_self).trans_lt (hF i)
    change MemLp ((F i - p i) : EuclideanSpace ℝ (Fin d) → ℝ) 2 μ
    exact hFiμ.sub (hp i)
  have hErrSum : lpNorm (fun x ↦ ∑ i, H i x) 2 μ ≤
      ∑ i, lpNorm (H i) 2 μ := by
    have hsum : (fun x ↦ ∑ i, H i x) = ∑ i, H i := by
      funext x
      simp only [Finset.sum_apply]
    rw [hsum]
    exact lpNorm_sum_le (fun i _ ↦ hErrMem i) one_le_two
  have hErrNorm :
      (eLpNorm (fun x ↦ ∑ i, (F i x - p i x)) 2 μ).toReal ≤
        ∑ i, (eLpNorm (fun x ↦ F i x - p i x) 2 μ).toReal := by
    simpa only [lpNorm, H] using hErrSum
  refine ⟨?_, hFGnorm, hErrNorm⟩
  simpa only [Finset.sum_apply] using hweakSum

end PaperFormalization.Internal

end
