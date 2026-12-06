module

public import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import PaperFormalization.Internal.HausdorffLipschitz

/-! # Positive finite Hausdorff mass of the unit sphere

Stereographic charts identify sphere neighborhoods with neighborhoods in a
codimension-one orthogonal complement. The inverse maps are Lipschitz on
compact parameter balls; a local forward map proves positivity. This includes
the zero-dimensional parameter space for a one-dimensional ambient space.
-/

set_option autoImplicit false

public section

open MeasureTheory Metric Module Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace PaperFormalization.Internal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Compactness and Lipschitz inverse stereographic charts give finite unit-sphere
measure, including when the chart dimension is zero. -/
theorem section5_unit_sphere_mass_lt_top (n : ℕ) [Fact (finrank ℝ V = n + 1)] :
    (Measure.euclideanHausdorffMeasure n : Measure V) (sphere 0 1) < ⊤ := by
  apply (isCompact_sphere (0 : V) 1).measure_lt_top_of_nhdsWithin
  intro x hx
  have hxnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  let v : sphere (0 : V) 1 := -⟨x, hx⟩
  have hv : ‖(v : V)‖ = 1 := by simp [v, hxnorm]
  have hvne : (v : V) ≠ 0 := by intro h; simp [h] at hv
  let W := (ℝ ∙ (v : V))ᗮ
  have hdim : finrank ℝ W = n := Submodule.finrank_orthogonal_span_singleton hvne
  let g : W → V := stereoInvFunAux (v : V) ∘ ((↑) : W → V)
  have hg : ContDiff ℝ 1 g :=
    (contDiff_stereoInvFunAux (v := (v : V))).comp W.subtypeL.contDiff
  obtain ⟨K, hK⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : W) 1) (isCompact_closedBall (0 : W) 1)
  have hfin : (Measure.euclideanHausdorffMeasure n : Measure V)
      (g '' closedBall 0 1) < ⊤ := by
    apply (euclideanHausdorffMeasure_image_le_of_lipschitzOnWith n hK).trans_lt
    rw [← hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      (isCompact_closedBall (0 : W) 1).measure_lt_top
  refine ⟨g '' closedBall 0 1, ?_, hfin⟩
  let e := stereographic hv
  have he0 : e ⟨x, hx⟩ = 0 := stereographic_neg_apply ⟨x, hx⟩
  have hxsource : (⟨x, hx⟩ : sphere (0 : V) 1) ∈ e.source := by
    change (⟨x, hx⟩ : sphere (0 : V) 1) ∉ {v}
    simp only [Set.mem_singleton_iff]
    intro heq
    have hxx : x = -x := congrArg Subtype.val heq
    have : x = 0 := by
      have hsm : (2 : ℝ) • x = 0 := by
        calc
          (2 : ℝ) • x = x + x := two_smul ℝ x
          _ = -x + x := congrArg (· + x) hxx
          _ = 0 := neg_add_cancel x
      exact (smul_eq_zero.mp hsm).resolve_left two_ne_zero
    simp [this] at hxnorm
  have h0 : e.symm 0 = ⟨x, hx⟩ := by
    rw [← he0]
    exact e.left_inv hxsource
  have hopen : IsOpen (e.symm '' ball (0 : W) 1) :=
    e.isOpen_image_symm_of_subset_target isOpen_ball (by
      change ball (0 : W) 1 ⊆ Set.univ
      exact Set.subset_univ _)
  have hxin : (⟨x, hx⟩ : sphere (0 : V) 1) ∈ e.symm '' ball (0 : W) 1 :=
    ⟨0, mem_ball_self zero_lt_one, h0⟩
  rw [← map_nhds_subtype_val (⟨x, hx⟩ : sphere (0 : V) 1)]
  apply Filter.mem_of_superset (hopen.mem_nhds hxin)
  rintro z ⟨w, hw, rfl⟩
  exact ⟨w, ball_subset_closedBall hw, rfl⟩

/-- A local forward stereographic chart transfers positive parameter-ball volume
back to positive unit-sphere measure. -/
theorem section5_unit_sphere_mass_pos (n : ℕ) [Fact (finrank ℝ V = n + 1)]
    (v : V) (hv : ‖v‖ = 1) :
    0 < (Measure.euclideanHausdorffMeasure n : Measure V) (sphere 0 1) := by
  have hvne : v ≠ 0 := by intro h; simp [h] at hv
  let W := (ℝ ∙ v)ᗮ
  have hdim : finrank ℝ W = n := Submodule.finrank_orthogonal_span_singleton hvne
  let e := stereographic hv
  let p : sphere (0 : V) 1 := ⟨-v, by simp [hv]⟩
  have hmem : innerSL ℝ v (-v) ≠ (1 : ℝ) := by norm_num [innerSL_apply_apply, hv]
  have hdiff : ContDiffAt ℝ 1 (stereoToFun v) (-v) :=
    contDiffOn_stereoToFun.contDiffAt
      ((isOpen_ne_fun (innerSL ℝ v).continuous continuous_const).mem_nhds hmem)
  obtain ⟨K, t, ht, hK⟩ := hdiff.exists_lipschitzOnWith
  have he0 : e p = 0 := stereographic_apply_neg ⟨v, by simp [hv]⟩
  have hpsource : p ∈ e.source := by
    change p ∉ ({⟨v, by simp [hv]⟩} : Set (sphere (0 : V) 1))
    simp only [Set.mem_singleton_iff]
    intro heq
    have heq' : -v = v := congrArg Subtype.val heq
    have hsm : (2 : ℝ) • v = 0 := by
      calc
        (2 : ℝ) • v = v + v := two_smul ℝ v
        _ = -v + v := congrArg (· + v) heq'.symm
        _ = 0 := neg_add_cancel v
    exact hvne ((smul_eq_zero.mp hsm).resolve_left two_ne_zero)
  have h0 : e.symm 0 = p := by rw [← he0]; exact e.left_inv hpsource
  have hcont : ContinuousAt (fun w : W => ((e.symm w : sphere (0 : V) 1) : V)) 0 :=
    continuous_subtype_val.continuousAt.comp (continuous_stereoInvFun hv).continuousAt
  have ht' : (fun w : W => ((e.symm w : sphere (0 : V) 1) : V)) ⁻¹' t ∈ 𝓝 0 := by
    apply hcont.preimage_mem_nhds
    simpa [h0, p] using ht
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp ht'
  have hball : ball (0 : W) r ⊆ stereoToFun v '' (sphere (0 : V) 1 ∩ t) := by
    intro w hw
    refine ⟨e.symm w, ⟨(e.symm w).property, hrt hw⟩, ?_⟩
    exact stereo_right_inv hv w
  have hbound := euclideanHausdorffMeasure_image_le_of_lipschitzOnWith n
    (hK.mono (Set.inter_subset_right (s := sphere (0 : V) 1)))
  have hpos : 0 < (Measure.euclideanHausdorffMeasure n : Measure W) (ball 0 r) := by
    rw [← hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact measure_ball_pos volume 0 hr
  apply pos_iff_ne_zero.mpr
  intro hz
  have himage : (Measure.euclideanHausdorffMeasure n : Measure W)
      (stereoToFun v '' (sphere (0 : V) 1 ∩ t)) = 0 := by
    apply le_antisymm _ zero_le
    apply hbound.trans
    have : (Measure.euclideanHausdorffMeasure n : Measure V) (sphere (0 : V) 1 ∩ t) = 0 :=
      measure_mono_null Set.inter_subset_left hz
    simp [this]
  exact hpos.ne' (measure_mono_null hball himage)

end PaperFormalization.Internal

end
