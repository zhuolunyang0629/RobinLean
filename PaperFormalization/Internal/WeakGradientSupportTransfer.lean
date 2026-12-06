module

public import PaperFormalization.Frozen.WeakGradient
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Transfer of weak gradients on a common support

A weak-gradient identity transfers to another open set when its intersection
with a closed common support lies in the original domain. The overlap condition
is explicit; deriving it for inward translations requires separate geometry.
-/

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Sobolev
open scoped Topology Manifold ContDiff

namespace PaperFormalization.Internal

/-- A weak-gradient identity transfers across open domains when the target
domain meets the closed common support only inside the original domain. -/
theorem has_weak_gradient_on_of_inter_support_subset
    {d : ℕ}
    {U V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hfg : has_weak_gradient_on U f g)
    (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume)
    (hK : IsClosed K)
    (hfsupp : Function.support f ⊆ K)
    (hgsupp : Function.support g ⊆ K)
    (hVU : (V : Set (EuclideanSpace ℝ (Fin d))) ∩ K ⊆
      (U : Set (EuclideanSpace ℝ (Fin d)))) :
    has_weak_gradient_on V f g := by
  classical
  refine ⟨hf.locallyIntegrableOn _, hg.locallyIntegrableOn _, ?_⟩
  intro v φ
  have hSclosed : IsClosed (K ∩ tsupport φ) := hK.inter (isClosed_tsupport φ)
  have hSU : K ∩ tsupport φ ⊆ (U : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx
    exact hVU ⟨φ.tsupport_subset hx.2, hx.1⟩
  have hdisjoint : Disjoint (U : Set (EuclideanSpace ℝ (Fin d)))ᶜ
      (K ∩ tsupport φ) :=
    Set.disjoint_left.mpr fun _ hxU hxS ↦ hxU (hSU hxS)
  obtain ⟨κ, hκzero, hκone, -⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed
      (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) U.isOpen.isClosed_compl hSclosed hdisjoint
      (n := ⊤)
  have hκ : ContDiff ℝ ∞ (κ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    κ.contMDiff.contDiff
  have hκsupport : tsupport (κ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆
      (U : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx
    by_contra hxU
    have hz : (κ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] 0 :=
      hκzero.filter_mono (nhds_le_nhdsSet hxU)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx
  let ψ : TestFunction U ℝ ⊤ :=
    ⟨(fun x ↦ κ x * φ x), hκ.mul φ.contDiff, φ.hasCompactSupport.mul_left,
      tsupport_mul_subset_left.trans hκsupport⟩
  have hψφ (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ K) :
      (ψ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x]
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    by_cases hxφ : x ∈ tsupport φ
    · have hκx : (κ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] 1 :=
        hκone.filter_mono
          (nhds_le_nhdsSet (show x ∈ K ∩ tsupport φ from ⟨hx, hxφ⟩))
      refine hκx.mono fun z hz ↦ ?_
      change κ z * φ z = φ z
      change κ z = 1 at hz
      rw [hz, one_mul]
    · have hφzero : (φ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hxφ
      refine hφzero.mono fun z hz ↦ ?_
      change κ z * φ z = φ z
      change φ z = 0 at hz
      rw [hz, mul_zero]
  have hleft (x : EuclideanSpace ℝ (Fin d)) :
      ψ x * inner ℝ v (g x) = φ x * inner ℝ v (g x) := by
    by_cases hx : x ∈ K
    · rw [(hψφ x hx).self_of_nhds]
    · have hgx : g x = 0 := by
        by_contra hgx
        exact hx (hgsupp hgx)
      simp only [hgx, inner_zero_right, mul_zero]
  have hright (x : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ v ψ : TestFunction U ℝ ⊤) x * f x =
        (TestFunction.lineDerivCLM ℝ v φ : TestFunction V ℝ ⊤) x * f x := by
    by_cases hx : x ∈ K
    · rw [TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply_of_le ψ le_top,
        TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply_of_le φ le_top,
        (hψφ x hx).fderiv_eq]
    · have hfx : f x = 0 := by
        by_contra hfx
        exact hx (hfsupp hfx)
      simp only [hfx, mul_zero]
  simpa only [hleft, hright] using hfg.2.2 v ψ

end PaperFormalization.Internal

end
