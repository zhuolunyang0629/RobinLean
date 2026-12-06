module

public import PaperFormalization.Internal.WeakGradientCompApproximation
import PaperFormalization.Internal.CompactSmoothCutoff
import PaperFormalization.Internal.H1InteriorCutoff
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# H¹ pullback under a C¹ diffeomorphism with bounded derivatives

For each test on the source, its image support is compact in the target.
An interior cutoff localizes the original H¹ pair to the whole space and is
one with zero gradient on that image. The whole-space pullback theorem then
gives the original test identity. The result requires no boundary regularity
and retains C¹ regularity for both maps.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev
open scoped Topology NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

/-- Pullback by a C¹ diffeomorphism with bounded forward and inverse derivatives
preserves H¹ and satisfies the weak chain rule with the adjoint derivative. -/
theorem has_weak_gradient_on_comp_diffeo {d : ℕ}
    (W Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (X Xinv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hXY : Set.MapsTo X Y W) (hXinvW : Set.MapsTo Xinv W Y)
    (hleft : ∀ y ∈ (Y : Set (EuclideanSpace ℝ (Fin d))), Xinv (X y) = y)
    (hright : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin d))), X (Xinv x) = x)
    (hX : ContDiffOn ℝ 1 X Y) (hXinv : ContDiffOn ℝ 1 Xinv W)
    (L : ℝ) (hXL : ∀ y ∈ (Y : Set (EuclideanSpace ℝ (Fin d))), ‖fderiv ℝ X y‖ ≤ L)
    (hXinvL : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin d))), ‖fderiv ℝ Xinv x‖ ≤ L)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hf : MemLp f 2 (volume.restrict W)) (hg : MemLp g 2 (volume.restrict W))
    (hfg : Sobolev.has_weak_gradient_on W f g) :
    MemLp (f ∘ X) 2 (volume.restrict Y) ∧
    MemLp (fun y => (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (g (X y))) 2
      (volume.restrict Y) ∧
    Sobolev.has_weak_gradient_on Y (f ∘ X)
      (fun y => (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (g (X y))) := by
  obtain ⟨C, hmap⟩ := exists_map_volume_restrict_le_smul W Y X Xinv hXY hXinvW
    hleft hright hX.continuousOn (hXinv.differentiableOn one_ne_zero) L hXinvL
  have hXm := hX.continuousOn.aemeasurable Y.isOpen.measurableSet (μ := volume)
  have hF : MemLp (f ∘ X) 2 (volume.restrict Y) :=
    memLp_two_comp_of_map_le (μ := volume.restrict (Y : Set (EuclideanSpace ℝ (Fin d)))) (ν := volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) (X := X) (C := C) hXm hmap (f := f) hf
  have hG : MemLp (fun y =>
      (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (g (X y))) 2 (volume.restrict Y) :=
    memLp_two_adjoint_fderiv_apply (Y := Y) (X := X) (L := L) hX hXL (q := g ∘ X) (memLp_two_comp_of_map_le (μ := volume.restrict (Y : Set (EuclideanSpace ℝ (Fin d)))) (ν := volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) (X := X) (C := C) hXm hmap (f := g) hg)
  refine ⟨hF, hG,
    locallyIntegrableOn_of_locallyIntegrable_restrict (hF.locallyIntegrable one_le_two),
    locallyIntegrableOn_of_locallyIntegrable_restrict (hG.locallyIntegrable one_le_two), ?_⟩
  intro v φ
  have hK : IsCompact (X '' tsupport φ) :=
    φ.hasCompactSupport.image_of_continuousOn (hX.continuousOn.mono φ.tsupport_subset)
  have hKW : X '' tsupport φ ⊆ (W : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hXY (φ.tsupport_subset hy)
  obtain ⟨χ, hχ, hcχ, hsχ, hχone, -, hχgrad⟩ :=
    exists_contDiff_compact_cutoff_of_isCompact hK hKW
  have hgrad_cont : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      ((hχ.of_le (by simp) : ContDiff ℝ 1 χ).continuous_fderiv one_ne_zero)
  have hgrad_support : tsupport (gradient χ) ⊆ tsupport χ := by
    change tsupport
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ χ) ⊆
        tsupport χ
    exact (tsupport_comp_subset
      (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)
      (fderiv ℝ χ)).trans (tsupport_fderiv_subset ℝ)
  have hgrad_compact : HasCompactSupport (gradient χ) :=
    hcχ.of_isClosed_subset (isClosed_tsupport _) hgrad_support
  have hχtop : MemLp χ ⊤ (volume.restrict W) :=
    hχ.continuous.memLp_top_of_hasCompactSupport hcχ _
  have hgradtop : MemLp (gradient χ) ⊤ (volume.restrict W) :=
    hgrad_cont.memLp_top_of_hasCompactSupport hgrad_compact _
  let P x := χ x * f x
  let Q x := χ x • g x + f x • gradient χ x
  have hPsupp : Function.support P ⊆ (W : Set (EuclideanSpace ℝ (Fin d))) :=
    (Function.support_mul_subset_left χ f).trans ((subset_tsupport χ).trans hsχ)
  have hQsupp : Function.support Q ⊆ (W : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx
    by_contra hxW
    have hxχ : x ∉ tsupport χ := fun h => hxW (hsχ h)
    have hzero : χ x = 0 := image_eq_zero_of_notMem_tsupport hxχ
    have hgzero : gradient χ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hxχ (hgrad_support h))
    exact hx (by simp only [Q, hzero, hgzero, zero_smul, smul_zero, add_zero])
  have hP : MemLp P 2 volume := by
    have hi : MemLp ((W : Set (EuclideanSpace ℝ (Fin d))).indicator P) 2 volume :=
      (memLp_indicator_iff_restrict W.isOpen.measurableSet.nullMeasurableSet).mpr (hχtop.mul hf)
    simpa only [Set.indicator_eq_self.mpr hPsupp] using hi
  have hQ : MemLp Q 2 volume := by
    have hi : MemLp ((W : Set (EuclideanSpace ℝ (Fin d))).indicator Q) 2 volume :=
      (memLp_indicator_iff_restrict W.isOpen.measurableSet.nullMeasurableSet).mpr
        ((hχtop.smul hg).add (hf.smul hgradtop))
    simpa only [Set.indicator_eq_self.mpr hQsupp] using hi
  have hPQ : has_weak_gradient_on ⊤ P Q :=
    has_weak_gradient_on_univ_mul_contDiff_of_tsupport_subset hfg hχ hcχ hsχ
  have hpull := has_weak_gradient_on_comp_of_univ W Y X hX L hXL C hmap P Q hP hQ hPQ
  have hPeq (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ tsupport φ) : P (X y) = f (X y) := by
    have hone := (hχone.filter_mono
      (nhds_le_nhdsSet (Set.mem_image_of_mem X hy))).self_of_nhds
    change χ (X y) * f (X y) = f (X y)
    rw [hone, one_mul]
  have hQeq (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ tsupport φ) : Q (X y) = g (X y) := by
    have hone := (hχone.filter_mono
      (nhds_le_nhdsSet (Set.mem_image_of_mem X hy))).self_of_nhds
    change χ (X y) • g (X y) + f (X y) • gradient χ (X y) = g (X y)
    rw [hone, hχgrad _ (Set.mem_image_of_mem X hy), one_smul, smul_zero, add_zero]
  have hφderiv (y : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction Y ℝ ⊤) y = fderiv ℝ φ y v := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ le_top]
  have hleft (y : EuclideanSpace ℝ (Fin d)) :
      φ y * inner ℝ v ((ContinuousLinearMap.adjoint (fderiv ℝ X y)) (Q (X y))) =
        φ y * inner ℝ v ((ContinuousLinearMap.adjoint (fderiv ℝ X y)) (g (X y))) := by
    by_cases hy : y ∈ tsupport φ
    · rw [hQeq y hy]
    · simp only [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hright (y : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction Y ℝ ⊤) y * (P ∘ X) y =
        (TestFunction.lineDerivCLM ℝ v φ : TestFunction Y ℝ ⊤) y * (f ∘ X) y := by
    rw [hφderiv]
    by_cases hy : y ∈ tsupport φ
    · simp only [Function.comp_def, hPeq y hy]
    · simp only [fderiv_of_notMem_tsupport ℝ hy, zero_apply, zero_mul]
  simpa only [hleft, hright] using hpull.2.2 v φ

end PaperFormalization.Internal

end
