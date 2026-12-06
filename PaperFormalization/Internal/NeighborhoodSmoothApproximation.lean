module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import PaperFormalization.Internal.CompactSmoothCutoff
import PaperFormalization.Internal.H1InteriorCutoff
import PaperFormalization.Internal.H1SmoothSequence
import PaperFormalization.Internal.WeakGradientBasic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Smooth compact approximation from a weak-gradient neighborhood

A square-integrable weak-gradient pair on a neighborhood of the closure of a
bounded open set admits smooth compactly supported approximants on that set.
One compact cutoff supplies both the whole-space smoothing input and the final
compact support. Its local germ preserves both values and actual gradients on
the original domain.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization.Sobolev
open scoped ContDiff Topology

namespace PaperFormalization.Internal

/-- A genuine weak-gradient neighborhood of a bounded domain supplies smooth
compactly supported approximants with both restricted L² errors small. -/
theorem exists_contDiff_compact_approx_of_weak_gradient_neighborhood
    {d : ℕ}
    {Ω V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩV : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (V : Set (EuclideanSpace ℝ (Fin d))))
    (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume)
    (hfg : has_weak_gradient_on V f g)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      MemLp F 2 volume ∧ MemLp (gradient F) 2 volume ∧
      (eLpNorm (fun x ↦ F x - f x) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal < δ ∧
      (eLpNorm (fun x ↦ gradient F x - g x) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal < δ := by
  obtain ⟨ξ, hξ, hcξ, hsξ, hξone, -, hξgrad_zero⟩ :=
    exists_contDiff_compact_cutoff_of_isCompact hΩ.isCompact_closure hΩV
  have hgrad_regular {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
      (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
      Continuous (gradient ψ) ∧ HasCompactSupport (gradient ψ) := by
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    exact ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hψ1.continuous_fderiv one_ne_zero),
      (hcψ.fderiv ℝ).comp_left
        (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)⟩
  have hgradξ := hgrad_regular hξ hcξ
  have hξtop : MemLp ξ ⊤ volume :=
    hξ.continuous.memLp_top_of_hasCompactSupport hcξ volume
  have hgradξtop : MemLp (gradient ξ) ⊤ volume :=
    hgradξ.1.memLp_top_of_hasCompactSupport hgradξ.2 volume
  let P : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ξ x * f x
  let Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ ξ x • g x + f x • gradient ξ x
  have hP : MemLp P 2 volume := hξtop.mul hf
  have hQ : MemLp Q 2 volume := (hξtop.smul hg).add (hf.smul hgradξtop)
  have hPQ : has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) P Q :=
    has_weak_gradient_on_univ_mul_contDiff_of_tsupport_subset hfg hξ hcξ hsξ
  let u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hP.toLp P
  let w : Lp (EuclideanSpace ℝ (Fin d)) 2 volume := hQ.toLp Q
  have hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] P := hP.coeFn_toLp
  have hw : (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume] Q :=
    hQ.coeFn_toLp
  have huw : has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) u w :=
    (has_weak_gradient_on_congr_ae (Ω := ⊤) hu.restrict hw.restrict).mpr hPQ
  obtain ⟨S, hS, hscalar_tendsto, hvector_tendsto⟩ :=
    exists_contDiff_sequence_tendsto_l2_pair u w huw
  have hscalar_eventually : ∀ᶠ n in atTop,
      (eLpNorm (fun x ↦ S n x - u x) 2 volume).toReal < δ :=
    hscalar_tendsto.eventually (Iio_mem_nhds hδ)
  have hvector_eventually : ∀ᶠ n in atTop,
      (eLpNorm (fun x ↦ gradient (S n) x - w x) 2 volume).toReal < δ :=
    hvector_tendsto.eventually (Iio_mem_nhds hδ)
  obtain ⟨n, hnscalar, hnvector⟩ := (hscalar_eventually.and hvector_eventually).exists
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ξ x * S n x
  have hFdiff : ContDiff ℝ ∞ F := hξ.mul (hS n).1
  have hFcompact : HasCompactSupport F := hcξ.mul_right
  have hgradF := hgrad_regular hFdiff hFcompact
  have hF : MemLp F 2 volume := hFdiff.continuous.memLp_of_hasCompactSupport hFcompact
  have hGF : MemLp (gradient F) 2 volume :=
    hgradF.1.memLp_of_hasCompactSupport hgradF.2
  have hξlocal (x : EuclideanSpace ℝ (Fin d))
      (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
      ξ =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) :=
    hξone.filter_mono (nhds_le_nhdsSet (subset_closure hx))
  have hP_eq (x : EuclideanSpace ℝ (Fin d))
      (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) : P x = f x := by
    change ξ x * f x = f x
    rw [(hξlocal x hx).self_of_nhds, one_mul]
  have hQ_eq (x : EuclideanSpace ℝ (Fin d))
      (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) : Q x = g x := by
    change ξ x • g x + f x • gradient ξ x = g x
    rw [(hξlocal x hx).self_of_nhds, hξgrad_zero x (subset_closure hx),
      one_smul, smul_zero, add_zero]
  have hF_local (x : EuclideanSpace ℝ (Fin d))
      (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) : F =ᶠ[𝓝 x] S n := by
    refine (hξlocal x hx).mono fun y hy ↦ ?_
    change ξ y * S n y = S n y
    rw [hy, one_mul]
  have huf : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f := by
    filter_upwards [hu.restrict, ae_restrict_mem Ω.isOpen.measurableSet] with x hux hx
    exact hux.trans (hP_eq x hx)
  have hwg : (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] g := by
    filter_upwards [hw.restrict, ae_restrict_mem Ω.isOpen.measurableSet] with x hwx hx
    exact hwx.trans (hQ_eq x hx)
  have hscalar_ae : (fun x ↦ F x - f x) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        (fun x ↦ S n x - u x) := by
    filter_upwards [huf, ae_restrict_mem Ω.isOpen.measurableSet] with x hux hx
    rw [(hF_local x hx).self_of_nhds, hux]
  have hvector_ae : (fun x ↦ gradient F x - g x) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        (fun x ↦ gradient (S n) x - w x) := by
    filter_upwards [hwg, ae_restrict_mem Ω.isOpen.measurableSet] with x hwx hx
    rw [(hF_local x hx).gradient_eq, hwx]
  have hscalarLp : MemLp (fun x ↦ S n x - u x) 2 volume :=
    (hS n).2.1.sub (Lp.memLp u)
  have hvectorLp : MemLp (fun x ↦ gradient (S n) x - w x) 2 volume :=
    (hS n).2.2.1.sub (Lp.memLp w)
  have hFerror : MemLp (fun x ↦ F x - f x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hF.sub hf).restrict _
  have hGFerror : MemLp (fun x ↦ gradient F x - g x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hGF.sub hg).restrict _
  have hscalar_le :
      (eLpNorm (fun x ↦ F x - f x) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
      (eLpNorm (fun x ↦ S n x - u x) 2 volume).toReal := by
    apply (ENNReal.toReal_le_toReal hFerror.eLpNorm_ne_top hscalarLp.eLpNorm_ne_top).mpr
    rw [eLpNorm_congr_ae hscalar_ae]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hvector_le :
      (eLpNorm (fun x ↦ gradient F x - g x) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
      (eLpNorm (fun x ↦ gradient (S n) x - w x) 2 volume).toReal := by
    apply (ENNReal.toReal_le_toReal hGFerror.eLpNorm_ne_top hvectorLp.eLpNorm_ne_top).mpr
    rw [eLpNorm_congr_ae hvector_ae]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  exact ⟨F, hFdiff, hFcompact, hF, hGF,
    hscalar_le.trans_lt hnscalar, hvector_le.trans_lt hnvector⟩

end PaperFormalization.Internal

end
