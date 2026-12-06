module

public import PaperFormalization.Internal.WeakGradientCompBound
public import PaperFormalization.Internal.WeakGradientCompSmooth
import PaperFormalization.Internal.WeakGradientBasic
import PaperFormalization.Internal.H1SmoothSequence
import PaperFormalization.Internal.WeakGradientPositivePartChain

/-!
# Pullback of whole-space H¹ pairs by smooth approximation

Whole-space simultaneous smoothing of the scalar and gradient representatives,
restricted volume domination, and the bounded adjoint derivative field give
strong convergence of both pullback components. Closedness of the weak-gradient
graph passes the classical chain rule to the original H¹ pair.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev
open scoped Topology NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

/-- The whole-space smoothing sequence also applies to arbitrary representatives. -/
lemma exists_contDiff_sequence_tendsto_l2_pair_of_memLp
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfg : has_weak_gradient_on ⊤ f g) :
    ∃ S : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ n, ContDiff ℝ ∞ (S n) ∧ MemLp (S n) 2 volume ∧
        MemLp (gradient (S n)) 2 volume ∧ has_weak_gradient_on ⊤ (S n) (gradient (S n))) ∧
      Filter.Tendsto (fun n => (eLpNorm (S n - f) 2 volume).toReal) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun n => (eLpNorm (gradient (S n) - g) 2 volume).toReal)
        Filter.atTop (𝓝 0) := by
  let u := hf.toLp f
  let w := hg.toLp g
  have hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] f := hf.coeFn_toLp
  have hw : (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume] g :=
    hg.coeFn_toLp
  have huw : has_weak_gradient_on ⊤ u w :=
    (has_weak_gradient_on_congr_ae hu.restrict hw.restrict).mpr hfg
  refine (exists_contDiff_sequence_tendsto_l2_pair u w huw).imp fun S hp => ?_
  have hs0 := hp.2.1
  have hg0 := hp.2.2
  have hs : Filter.Tendsto (fun n => (eLpNorm (S n - f) 2 volume).toReal)
      Filter.atTop (𝓝 0) := by
    have heq (n : ℕ) : eLpNorm (S n - f) 2 volume = eLpNorm (S n - (u : EuclideanSpace ℝ (Fin d) → ℝ)) 2 volume :=
      eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub hu.symm)
    simp_rw [heq]
    exact hs0
  have hgs : Filter.Tendsto (fun n => (eLpNorm (gradient (S n) - g) 2 volume).toReal)
      Filter.atTop (𝓝 0) := by
    have heq (n : ℕ) : eLpNorm (gradient (S n) - g) 2 volume =
        eLpNorm (gradient (S n) - (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) 2 volume :=
      eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub hw.symm)
    simp_rw [heq]
    exact hg0
  exact ⟨hp.1, hs, hgs⟩

/-- Whole-space H¹ pairs obey the pullback weak chain rule on the open source. -/
theorem has_weak_gradient_on_comp_of_univ
    {d : ℕ} (W Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hX : ContDiffOn ℝ 1 X Y) (L : ℝ)
    (hXL : ∀ y ∈ (Y : Set (EuclideanSpace ℝ (Fin d))), ‖fderiv ℝ X y‖ ≤ L)
    (C : ℝ≥0) (hmap : Measure.map X (volume.restrict Y) ≤
      (C : ℝ≥0∞) • volume.restrict W)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfg : has_weak_gradient_on ⊤ f g) :
    has_weak_gradient_on Y (f ∘ X)
      (fun y => (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (g (X y))) := by
  refine (exists_contDiff_sequence_tendsto_l2_pair_of_memLp f g hf hg hfg).elim
    fun S hp => ?_
  have hS := hp.1
  have hs := hp.2.1
  have hgs := hp.2.2
  have hXm := hX.continuousOn.aemeasurable Y.isOpen.measurableSet (μ := volume)
  have hSf (n : ℕ) : MemLp (S n ∘ X) 2 (volume.restrict Y) :=
    memLp_two_comp_of_map_le (μ := volume.restrict (Y : Set (EuclideanSpace ℝ (Fin d)))) (ν := volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) (X := X) (C := C) hXm hmap (f := S n) (MemLp.restrict (W : Set (EuclideanSpace ℝ (Fin d))) (hS n).2.1)
  have hSg (n : ℕ) : MemLp
      (fun y => (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (gradient (S n) (X y))) 2
        (volume.restrict Y) :=
    memLp_two_adjoint_fderiv_apply (Y := Y) (X := X) (L := L) hX hXL (q := gradient (S n) ∘ X)
      (memLp_two_comp_of_map_le (μ := volume.restrict (Y : Set (EuclideanSpace ℝ (Fin d)))) (ν := volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) (X := X) (C := C) hXm hmap (f := gradient (S n)) (MemLp.restrict (W : Set (EuclideanSpace ℝ (Fin d))) (hS n).2.2.1))
  have hF : MemLp (f ∘ X) 2 (volume.restrict Y) :=
    memLp_two_comp_of_map_le (μ := volume.restrict (Y : Set (EuclideanSpace ℝ (Fin d)))) (ν := volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) (X := X) (C := C) hXm hmap (f := f) (MemLp.restrict (W : Set (EuclideanSpace ℝ (Fin d))) hf)
  have hG : MemLp (fun y =>
      (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (g (X y))) 2 (volume.restrict Y) :=
    memLp_two_adjoint_fderiv_apply (Y := Y) (X := X) (L := L) hX hXL (q := g ∘ X)
      (memLp_two_comp_of_map_le (μ := volume.restrict (Y : Set (EuclideanSpace ℝ (Fin d)))) (ν := volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) (X := X) (C := C) hXm hmap (f := g) (MemLp.restrict (W : Set (EuclideanSpace ℝ (Fin d))) hg))
  have hscalar := tendsto_lpNorm_two_comp_zero_of_map_le (μ := volume.restrict (Y : Set (EuclideanSpace ℝ (Fin d)))) (ν := volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) (X := X) (C := C) hXm hmap (f := fun n => S n - f)
    (fun n => MemLp.restrict (W : Set (EuclideanSpace ℝ (Fin d))) ((hS n).2.1.sub hf))
    (tendsto_lpNorm_two_restrict_zero volume (W : Set (EuclideanSpace ℝ (Fin d))) (fun n => S n - f) (fun n => (hS n).2.1.sub hf) hs)
  have hvector := tendsto_lpNorm_two_adjoint_fderiv_apply_zero (Y := Y) (X := X) (L := L) hX hXL
    (q := fun n => (gradient (S n) - g) ∘ X)
    (fun n => memLp_two_comp_of_map_le (μ := volume.restrict (Y : Set (EuclideanSpace ℝ (Fin d)))) (ν := volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) (X := X) (C := C) hXm hmap (f := gradient (S n) - g)
      (MemLp.restrict (W : Set (EuclideanSpace ℝ (Fin d))) ((hS n).2.2.1.sub hg)))
    (tendsto_lpNorm_two_comp_zero_of_map_le (μ := volume.restrict (Y : Set (EuclideanSpace ℝ (Fin d)))) (ν := volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) (X := X) (C := C) hXm hmap (f := fun n => gradient (S n) - g)
      (fun n => MemLp.restrict (W : Set (EuclideanSpace ℝ (Fin d))) ((hS n).2.2.1.sub hg))
      (tendsto_lpNorm_two_restrict_zero volume (W : Set (EuclideanSpace ℝ (Fin d))) (fun n => gradient (S n) - g) (fun n => (hS n).2.2.1.sub hg) hgs))
  apply has_weak_gradient_on_of_tendsto_l2_pair
    (f := fun n => S n ∘ X)
    (g := fun n y => (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (gradient (S n) (X y)))
    (u := f ∘ X) (w := fun y => (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (g (X y)))
    hSf hSg hF hG
    (fun n => has_weak_gradient_on_comp_contDiffOn Y ((hS n).1.of_le (by simp)) hX)
  · simpa only [Function.comp_def, Pi.sub_def, Pi.sub_apply] using hscalar
  · simpa only [Function.comp_def, Pi.sub_def, Pi.sub_apply, map_sub] using hvector

end PaperFormalization.Internal

end
