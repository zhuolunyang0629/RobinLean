module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.NormNum

/-!
# Restricted volume and L² transfer

The inverse derivative bound controls its determinant uniformly by compactness
of an operator-norm ball. The area inequality then bounds the pushforward of
restricted source volume. Membership and strong L² convergence transfer under
this domination without any global Lipschitz assumption.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev
open scoped Topology NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

/-- The determinant is uniformly bounded on an operator-norm ball. -/
lemma exists_bound_abs_det_of_opNorm_le {d : ℕ} (L : ℝ) :
    ∃ C : ℝ≥0, ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      ‖A‖ ≤ L → |A.det| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall
    (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) L).bddAbove_image
      ContinuousLinearMap.continuous_det.abs.continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩, ?_⟩
  intro A hA
  exact (hC (Set.mem_image_of_mem _ (by simpa only [Metric.mem_closedBall, dist_zero_right]
    using hA))).trans (le_max_left _ _)

/-- Bounded derivatives of the inverse give restricted volume domination. -/
lemma exists_map_volume_restrict_le_smul {d : ℕ}
    (W Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (X Xinv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hXY : Set.MapsTo X Y W) (hXinvW : Set.MapsTo Xinv W Y)
    (hleft : ∀ y ∈ (Y : Set (EuclideanSpace ℝ (Fin d))), Xinv (X y) = y)
    (hright : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin d))), X (Xinv x) = x)
    (hX : ContinuousOn X Y) (hXinv : DifferentiableOn ℝ Xinv W)
    (L : ℝ) (hXinvL : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin d))),
      ‖fderiv ℝ Xinv x‖ ≤ L) :
    ∃ C : ℝ≥0, Measure.map X (volume.restrict Y) ≤
      (C : ℝ≥0∞) • volume.restrict W := by
  obtain ⟨C, hC⟩ := exists_bound_abs_det_of_opNorm_le (d := d) L
  refine ⟨C, ?_⟩
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply_of_aemeasurable (hX.aemeasurable Y.isOpen.measurableSet) hs,
    Measure.smul_apply, Measure.restrict_apply hs]
  have heq : X ⁻¹' s ∩ (Y : Set (EuclideanSpace ℝ (Fin d))) =
      Xinv '' (s ∩ (W : Set (EuclideanSpace ℝ (Fin d)))) := by
    ext y
    constructor
    · intro hy
      exact ⟨X y, ⟨hy.1, hXY hy.2⟩, hleft y hy.2⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa only [Set.mem_preimage, hright x hx.2] using hx.1, hXinvW hx.2⟩
  rw [Measure.restrict_apply' Y.isOpen.measurableSet, heq]
  change volume (Xinv '' (s ∩ (W : Set (EuclideanSpace ℝ (Fin d))))) ≤
    (C : ℝ≥0∞) * volume (s ∩ (W : Set (EuclideanSpace ℝ (Fin d))))
  calc
    volume (Xinv '' (s ∩ (W : Set (EuclideanSpace ℝ (Fin d))))) ≤
        ∫⁻ x in s ∩ (W : Set (EuclideanSpace ℝ (Fin d))),
          ENNReal.ofReal |(fderiv ℝ Xinv x).det| ∂volume :=
      addHaar_image_le_lintegral_abs_det_fderiv volume (hs.inter W.isOpen.measurableSet)
        (fun x hx => ((hXinv x hx.2).differentiableAt (W.isOpen.mem_nhds hx.2)).hasFDerivAt.hasFDerivWithinAt)
    _ ≤ ∫⁻ _x in s ∩ (W : Set (EuclideanSpace ℝ (Fin d))), (C : ℝ≥0∞) ∂volume := by
      apply setLIntegral_mono' (hs.inter W.isOpen.measurableSet)
      intro x hx
      exact (ENNReal.ofReal_le_ofReal (hC _ (hXinvL x hx.2))).trans_eq (by simp)
    _ = (C : ℝ≥0∞) * volume (s ∩ (W : Set (EuclideanSpace ℝ (Fin d)))) := by
      rw [lintegral_const, Measure.restrict_apply_univ]

/-- Restricted measure domination transfers L² membership under composition. -/
lemma memLp_two_comp_of_map_le
    {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] {μ : Measure α} {ν : Measure β}
    {X : α → β} (hX : AEMeasurable X μ) {C : ℝ≥0}
    (hmap : Measure.map X μ ≤ (C : ℝ≥0∞) • ν)
    {f : β → F} (hf : MemLp f 2 ν) : MemLp (f ∘ X) 2 μ :=
  (hf.of_measure_le_smul ENNReal.coe_ne_top hmap).comp_of_map hX

/-- An explicit L² bound for composition under restricted measure domination. -/
lemma lpNorm_two_comp_le_of_map_le
    {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] {μ : Measure α} {ν : Measure β}
    {X : α → β} (hX : AEMeasurable X μ) {C : ℝ≥0}
    (hmap : Measure.map X μ ≤ (C : ℝ≥0∞) • ν)
    {f : β → F} (hf : MemLp f 2 ν) :
    (eLpNorm (f ∘ X) 2 μ).toReal ≤
      ((C : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal * (eLpNorm f 2 ν).toReal := by
  have hfm := hf.of_measure_le_smul ENNReal.coe_ne_top hmap
  have hle : eLpNorm (f ∘ X) 2 μ ≤ eLpNorm f 2 ((C : ℝ≥0∞) • ν) := by
    rw [← eLpNorm_map_measure hfm.aestronglyMeasurable hX]
    exact eLpNorm_mono_measure f hmap
  have ht := ENNReal.toReal_mono (hf.smul_measure ENNReal.coe_ne_top).eLpNorm_ne_top hle
  simpa only [eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), smul_eq_mul, ENNReal.toReal_mul] using ht

/-- The same measure bound transports strong L² convergence to zero. -/
lemma tendsto_lpNorm_two_comp_zero_of_map_le
    {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] {μ : Measure α} {ν : Measure β}
    {X : α → β} (hX : AEMeasurable X μ) {C : ℝ≥0}
    (hmap : Measure.map X μ ≤ (C : ℝ≥0∞) • ν)
    {f : ℕ → β → F} (hf : ∀ n, MemLp (f n) 2 ν)
    (ht : Filter.Tendsto (fun n => (eLpNorm (f n) 2 ν).toReal) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n => (eLpNorm (f n ∘ X) 2 μ).toReal) Filter.atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg)
    (fun n => lpNorm_two_comp_le_of_map_le hX hmap (hf n))
  simpa only [mul_zero] using ht.const_mul
    (((C : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal)

/-- Restriction to an arbitrary region preserves L² convergence to zero. -/
lemma tendsto_lpNorm_two_restrict_zero
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    (μ : Measure α) (s : Set α) (a : ℕ → α → F)
    (ha : ∀ n, MemLp (a n) 2 μ)
    (hat : Filter.Tendsto (fun n => (eLpNorm (a n) 2 μ).toReal) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n => (eLpNorm (a n) 2 (μ.restrict s)).toReal) Filter.atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _ hat
  intro n
  exact ENNReal.toReal_mono (ha n).eLpNorm_ne_top
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

end PaperFormalization.Internal

end
