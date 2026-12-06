module

public import PaperFormalization.Internal.WeakGradientPositivePartApprox
import PaperFormalization.Internal.H1InteriorCutoff
import PaperFormalization.Internal.CompactSmoothCutoff
import PaperFormalization.Internal.WeakGradientBasic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The positive-part rule for weak gradients on open sets

An interior cutoff reduces each test identity to the whole-space positive-part
rule. The cutoff equals one and has zero gradient on the support of the test.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization.Sobolev
open scoped Topology

namespace PaperFormalization.Internal

/-- Stampacchia’s positive-part rule for the adopted weak gradient. -/
theorem has_weak_gradient_on_max_zero
    {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hug : PaperFormalization.Sobolev.has_weak_gradient_on Ω u g) :
    PaperFormalization.Sobolev.has_weak_gradient_on Ω
      (fun x ↦ max (u x) 0) (fun x ↦ if 0 < u x then g x else 0) := by
  classical
  have hV : MemLp (fun x => if 0 < u x then g x else 0) 2 (volume.restrict Ω) :=
    MemLp.indicator (nullMeasurableSet_lt aemeasurable_const
      hu.aestronglyMeasurable.aemeasurable) hg
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
      (hu.pos_part.locallyIntegrable one_le_two),
    locallyIntegrableOn_of_locallyIntegrable_restrict (hV.locallyIntegrable one_le_two), ?_⟩
  intro v φ
  obtain ⟨χ, hχ, hcχ, hsχ, hχone, -, hχgrad⟩ :=
    exists_contDiff_compact_cutoff_of_isCompact φ.hasCompactSupport φ.tsupport_subset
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
  have hχtop : MemLp χ ⊤ (volume.restrict Ω) :=
    hχ.continuous.memLp_top_of_hasCompactSupport hcχ _
  have hgradtop : MemLp (gradient χ) ⊤ (volume.restrict Ω) :=
    hgrad_cont.memLp_top_of_hasCompactSupport hgrad_compact _
  let P x := χ x * u x
  let Q x := χ x • g x + u x • gradient χ x
  have hPsupp : Function.support P ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (Function.support_mul_subset_left χ u).trans ((subset_tsupport χ).trans hsχ)
  have hQsupp : Function.support Q ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx
    by_contra hxΩ
    have hxχ : x ∉ tsupport χ := fun h => hxΩ (hsχ h)
    have hzero : χ x = 0 := image_eq_zero_of_notMem_tsupport hxχ
    have hgzero : gradient χ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hxχ (hgrad_support h))
    exact hx (by simp only [Q, hzero, hgzero, zero_smul, smul_zero, add_zero])
  have hP : MemLp P 2 volume := by
    have hi : MemLp ((Ω : Set (EuclideanSpace ℝ (Fin d))).indicator P) 2 volume :=
      (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr (hχtop.mul hu)
    simpa only [Set.indicator_eq_self.mpr hPsupp] using hi
  have hQ : MemLp Q 2 volume := by
    have hi : MemLp ((Ω : Set (EuclideanSpace ℝ (Fin d))).indicator Q) 2 volume :=
      (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr
        ((hχtop.smul hg).add (hu.smul hgradtop))
    simpa only [Set.indicator_eq_self.mpr hQsupp] using hi
  have hPQ : has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) P Q :=
    has_weak_gradient_on_univ_mul_contDiff_of_tsupport_subset hug hχ hcχ hsχ
  let U := hP.toLp P
  let W := hQ.toLp Q
  have hUW : has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) U W :=
    (has_weak_gradient_on_congr_ae hP.coeFn_toLp.restrict hQ.coeFn_toLp.restrict).mpr hPQ
  have hpos := has_weak_gradient_on_univ_max_zero U W hUW
  have hposP : has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (fun x => max (P x) 0) (fun x => if 0 < P x then Q x else 0) := by
    apply (has_weak_gradient_on_congr_ae (Ω := ⊤) _ _).mp hpos
    · exact hP.coeFn_toLp.restrict.mono (fun x hx => congrArg (fun t => max t 0) hx)
    · filter_upwards [hP.coeFn_toLp.restrict, hQ.coeFn_toLp.restrict] with x hx hy
      simp only [U, W, hx, hy]
  have hPeq (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ tsupport φ) : P x = u x := by
    have hone := (hχone.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
    change χ x * u x = u x
    rw [hone, one_mul]
  have hQeq (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ tsupport φ) : Q x = g x := by
    have hone := (hχone.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
    change χ x • g x + u x • gradient χ x = g x
    rw [hone, hχgrad x hx, one_smul, smul_zero, add_zero]
  let ψ : TestFunction ⊤ ℝ ⊤ := ⟨φ, φ.contDiff, φ.hasCompactSupport, Set.subset_univ _⟩
  have hφderiv (x : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤) x = fderiv ℝ φ x v := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ le_top]
  have hψderiv (x : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ v ψ : TestFunction ⊤ ℝ ⊤) x = fderiv ℝ φ x v := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le ψ le_top]
    rfl
  have hleft (x : EuclideanSpace ℝ (Fin d)) :
      ψ x * inner ℝ v (if 0 < P x then Q x else 0) =
        φ x * inner ℝ v (if 0 < u x then g x else 0) := by
    change φ x * _ = _
    by_cases hx : x ∈ tsupport φ
    · rw [hPeq x hx, hQeq x hx]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hright (x : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ v ψ : TestFunction ⊤ ℝ ⊤) x * max (P x) 0 =
        (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤) x * max (u x) 0 := by
    rw [hψderiv, hφderiv]
    by_cases hx : x ∈ tsupport φ
    · rw [hPeq x hx]
    · simp only [fderiv_of_notMem_tsupport ℝ hx, zero_apply, zero_mul]
  simpa only [hleft, hright] using hposP.2.2 v ψ
end PaperFormalization.Internal

end
