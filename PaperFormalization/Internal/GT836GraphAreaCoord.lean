module

public import PaperFormalization.Internal.GT836GraphAreaCoordStatement
public import PaperFormalization.Internal.GT836GraphAreaCoordDeriv
public import PaperFormalization.Internal.GT836GraphAreaCoordMeasure
public import PaperFormalization.Internal.GT836GraphArea
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Graph area formula in coordinate-`j` form

Reduction to the base graph area formula `gt836_graph_area` through the frame `gt836FrameAt` (an isometry carrying the
product frame onto `ℝ^n` with normal variable the `j`-th coordinate), the plane inclusion `ι`, and transfer of the
restricted Euclidean Hausdorff measures along isometric measurable embeddings.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace PaperFormalization.Internal

/-- Graph area formula in coordinate-`j` form. -/
theorem gt836_graph_area_coord : gt836_graph_area_coord_statement := by
  intro n j
  cases n with
  | zero => exact j.elim0
  | succ m =>
  intro E e P O b hb hP S hS hSO hSj F hF
  simp only [Nat.add_sub_cancel]
  let K := gt836FrameAt m j
  let ι := gt836PlaneIncl m j
  have hι : Isometry ι := ι.isometry
  have hιce : Topology.IsClosedEmbedding ι := hι.isClosedEmbedding
  have hιme : MeasurableEmbedding ι := hιce.measurableEmbedding
  have hKme : MeasurableEmbedding K := K.toHomeomorph.measurableEmbedding
  have hrange : ∀ x : E, x j = 0 → x ∈ Set.range ι := fun x hx => gt836PlaneIncl_exists m j x hx
  -- the graph and its key identity
  let b' : EuclideanSpace ℝ (Fin m) → ℝ := fun y => b (ι y)
  let graph : EuclideanSpace ℝ (Fin m) → WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) :=
    fun y => WithLp.toLp 2 (y, b' y)
  have hkey : ∀ y, K (graph y) = ι y + b (ι y) • e := fun y =>
    gt836FrameAt_apply_eq m j y (b' y)
  let W' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)) :=
    ⟨ι ⁻¹' (O : Set E), O.isOpen.preimage ι.continuous⟩
  have hb' : ContDiffOn ℝ 1 b' (W' : Set _) :=
    hb.comp ι.toContinuousLinearMap.contDiff.contDiffOn (fun y hy => hy)
  let S' : Set (EuclideanSpace ℝ (Fin m)) := ι ⁻¹' S
  have hS' : IsCompact S' := hιce.isCompact_preimage hS
  have hS'W : S' ⊆ (W' : Set _) := fun y hy => hSO hy
  let Γ : Set E := (fun y => y + b y • e) '' S
  have hbc : ContinuousOn b S := hb.continuousOn.mono hSO
  have hΓc : IsCompact Γ :=
    hS.image_of_continuousOn (continuousOn_id.add (hbc.smul continuousOn_const))
  have hΓm : MeasurableSet Γ := hΓc.isClosed.measurableSet
  have hΓr : Γ ⊆ Set.range K := fun x _ => ⟨K.symm x, by simp [K]⟩
  have hpre : K ⁻¹' Γ = graph '' S' := by
    ext z
    constructor
    · rintro ⟨x, hxS, hx⟩
      obtain ⟨y, hy⟩ := hrange x (hSj x hxS)
      refine ⟨y, ?_, ?_⟩
      · show ι y ∈ S
        rw [hy]; exact hxS
      · apply K.injective
        rw [hkey, hy]
        exact hx
    · rintro ⟨y, hy, rfl⟩
      exact ⟨ι y, hy, (hkey y).symm⟩
  have hFK : ContinuousOn (fun z => F (K z)) (graph '' S') := by
    rw [← hpre]
    exact hF.comp K.continuous.continuousOn (fun z hz => hz)
  have hmain := gt836_graph_area m W' b' hb' S' hS' hS'W (fun z => F (K z)) hFK
  obtain ⟨hint, -, heq⟩ := hmain
  have hintΓ : IntegrableOn F Γ (Measure.euclideanHausdorffMeasure m : Measure E) := by
    rw [gt836_integrableOn_preimage K.isometry hKme m hΓm hΓr F, hpre]
    exact hint
  refine ⟨hintΓ, ?_⟩
  rw [gt836_integral_restrict_preimage K.isometry hKme m hΓm hΓr F, hpre, heq]
  have hSr : S ⊆ Set.range ι := fun x hx => hrange x (hSj x hx)
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  rw [gt836_integral_restrict_preimage hι hιme m hSm hSr, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  have hS'm : MeasurableSet S' := hS'.isClosed.measurableSet
  refine setIntegral_congr_fun hS'm (fun y hy => ?_)
  have hyO : ι y ∈ (O : Set E) := hSO hy
  have hnorm : ‖fderiv ℝ b' y‖ = ‖fderiv ℝ b (ι y)‖ := gt836_norm_fderiv_comp_incl m j O b hb hP hyO
  simp only [b'] at hnorm ⊢
  rw [hnorm, hkey]

end PaperFormalization.Internal
