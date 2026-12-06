module

public import PaperFormalization.Internal.GT836TraceChartPullback
public import PaperFormalization.Internal.CompactSmoothCutoff
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Trace through a chart: smooth approximation and convergent pullbacks

Dense ambient smooth approximants `f_k → u` in `H¹(W)` give `C¹` cut-off pullbacks
`g_k = χ · (f_k ∘ Φ)` whose `H¹(W')` realizations converge to `U = u ∘ Φ`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836TraceChart

open PaperFormalization.Sobolev in
/-- Smooth approximation of `u` and the corresponding `C¹` pullbacks converge to `U` in `H¹(W')`. -/
theorem approx {n : ℕ} {W W' : O n}
    (hWb : Bornology.IsBounded (W : Set (E n))) (hWL : Geometry.has_lipschitz_boundary W)
    (hW'b : Bornology.IsBounded (W' : Set (E n)))
    {Φ Φinv : E n → E n} {O' : Set (E n)} {L : ℝ}
    (hO' : IsOpen O') (hclO' : closure (W' : Set (E n)) ⊆ O') (hL : 0 < L)
    (hΦ : ContDiffOn ℝ 1 Φ O') (hΦL : ∀ x ∈ O', ‖fderiv ℝ Φ x‖ ≤ L)
    (hleft : ∀ x ∈ O', Φinv (Φ x) = x) (hLip : LipschitzOnWith (Real.toNNReal L) Φinv (Φ '' O'))
    (hmaps : Set.MapsTo Φ (W' : Set (E n)) (W : Set (E n)))
    (u : h1_subspace W) (U : h1_subspace W')
    (hU : (U.val.fst : E n → ℝ) =ᵐ[volume.restrict (W' : Set (E n))]
      (fun x => (u.val.fst : E n → ℝ) (Φ x))) :
    ∃ (f : ℕ → E n → ℝ) (w : ℕ → h1_subspace W) (g : ℕ → E n → ℝ) (V : ℕ → h1_subspace W'),
      (∀ k, ContDiff ℝ ∞ (f k) ∧ HasCompactSupport (f k)) ∧
      (∀ k, ((w k).val.fst : E n → ℝ) =ᵐ[volume.restrict (W : Set (E n))] f k) ∧
      (∀ k, ContDiff ℝ 1 (g k) ∧ HasCompactSupport (g k)) ∧
      (∀ k, ∀ x ∈ closure (W' : Set (E n)), g k x = f k (Φ x)) ∧
      (∀ k, ((V k).val.fst : E n → ℝ) =ᵐ[volume.restrict (W' : Set (E n))] g k) ∧
      Tendsto w atTop (𝓝 u) ∧ Tendsto V atTop (𝓝 U) := by
  classical
  have hW'O : (W' : Set (E n)) ⊆ O' := subset_closure.trans hclO'
  have hΦm : AEMeasurable Φ (volume.restrict (W' : Set (E n))) :=
    (hΦ.continuousOn.mono hW'O).aemeasurable W'.isOpen.measurableSet
  have hmap : Measure.map Φ (volume.restrict (W' : Set (E n))) ≤
      ((Real.toNNReal L ^ n : ℝ≥0) : ℝ≥0∞) • volume.restrict (W : Set (E n)) := by
    have h := map_restrict_le n W'.isOpen.measurableSet (Φ := Φ) (Φinv := Φinv)
      (R := (W : Set (E n)))
      (by rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]; exact hΦm) hmaps
      (fun x hx => hleft x (hW'O hx)) (hLip.mono (Set.image_mono hW'O))
    rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h
  have hac : Measure.map Φ (volume.restrict (W' : Set (E n))) ≪ volume.restrict (W : Set (E n)) :=
    Measure.absolutelyContinuous_of_le_smul hmap
  obtain ⟨χ, hχ, hcχ, hsχ, hχone, -, -⟩ := exists_contDiff_compact_cutoff_of_isCompact
    (U := ⟨O', hO'⟩) hW'b.isCompact_closure hclO'
  obtain ⟨e, he, -, hdense⟩ := exists_denseRange_linearMap_testFunction_h1_subspace hWb hWL
  choose φ hφ using fun k : ℕ => (Metric.denseRange_iff.mp hdense) u (1 / ((k : ℝ) + 1))
    (by positivity)
  have hconv : Tendsto (fun k => e (φ k)) atTop (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (hφ k).le
  have hcut (k : ℕ) := cutoff_comp hO' hclO' hΦ hχ hcχ hsχ hχone (f := φ k)
    ((φ k).contDiff.of_le (by simp))
  choose V hV1 hV2 using fun k => exists_h1_of_contDiff W' (hcut k).1 (hcut k).2.1
  have hpb1 (k : ℕ) : (fun x => (e (φ k)).val.fst (Φ x)) =ᵐ[volume.restrict (W' : Set (E n))]
      fun x => φ k (Φ x) := ae_eq_comp' hΦm (he (φ k)).1 hac
  have hpb2 (k : ℕ) : (fun x => (e (φ k)).val.snd (Φ x)) =ᵐ[volume.restrict (W' : Set (E n))]
      fun x => gradient (φ k) (Φ x) := ae_eq_comp' hΦm (he (φ k)).2 hac
  have hVfst (k : ℕ) : ∀ᵐ x ∂volume.restrict (W' : Set (E n)),
      (V k).val.fst x = (e (φ k)).val.fst (Φ x) := by
    filter_upwards [hV1 k, hpb1 k, ae_restrict_mem W'.isOpen.measurableSet] with x h1 h2 hx
    exact h1.trans (((hcut k).2.2.1 x (subset_closure hx)).trans h2.symm)
  have hVsnd (k : ℕ) : ∀ᵐ x ∂volume.restrict (W' : Set (E n)),
      (V k).val.snd x = (ContinuousLinearMap.adjoint (fderiv ℝ Φ x)) ((e (φ k)).val.snd (Φ x)) := by
    filter_upwards [hV2 k, hpb2 k, ae_restrict_mem W'.isOpen.measurableSet] with x h1 h2 hx
    exact h1.trans (((hcut k).2.2.2 x (subset_closure hx)).trans
      (congrArg (ContinuousLinearMap.adjoint (fderiv ℝ Φ x)) h2.symm))
  have hM : ∀ᵐ x ∂volume.restrict (W' : Set (E n)),
      ‖ContinuousLinearMap.adjoint (fderiv ℝ Φ x)‖ ≤ L := by
    filter_upwards [ae_restrict_mem W'.isOpen.measurableSet] with x hx
    rw [LinearIsometryEquiv.norm_map]
    exact hΦL x (hW'O hx)
  have hVlim := tendsto_of_pullback hΦm hmap hL.le
    (fun x => ContinuousLinearMap.adjoint (fderiv ℝ Φ x)) hM hconv hVfst hVsnd hU
  exact ⟨fun k => φ k, fun k => e (φ k), fun k x => χ x * φ k (Φ x), V,
    fun k => ⟨(φ k).contDiff, (φ k).hasCompactSupport⟩, fun k => (he (φ k)).1,
    fun k => ⟨(hcut k).1, (hcut k).2.1⟩, fun k => (hcut k).2.2.1, hV1, hconv, hVlim⟩

end PaperFormalization.Internal.GT836TraceChart

end
