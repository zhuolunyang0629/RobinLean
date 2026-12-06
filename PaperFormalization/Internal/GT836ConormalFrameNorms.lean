module

public import PaperFormalization.Internal.GT836ConormalFrameAffine
public import PaperFormalization.Internal.GT836BundleC1BetaComp
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Frame transport: norms under `A ξ = p + L ξ`

Flux sup/Hölder norms do not increase under the isometric pullback; the essential sup on
`A⁻¹W ∩ B(0, ρ)` is bounded by the one on `W ∩ T` when `B(p, ρ) ⊆ T`; the `C¹,β` quantity
transfers back through `A⁻¹` with factor `3` (composition estimate, `L = 1`, `Nχ = 0`). -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

section
variable {n : ℕ} (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
  (p : EuclideanSpace ℝ (Fin n))

/-- Sup norm and Hölder seminorm do not increase under pullback by an isometry mapping
`G'` into `G`. -/
theorem gt836_v10_frame_flux_le (β : ℝ≥0) (G' G : Set (EuclideanSpace ℝ (Fin n)))
    (hGG : ∀ ξ ∈ G', gt836V10FrameMap L p ξ ∈ G) (q : EuclideanSpace ℝ (Fin n) → ℝ) :
    PaperFormalization.Section3.section3SupNorm G' (fun ξ => q (gt836V10FrameMap L p ξ)) +
        PaperFormalization.Section3.section3HolderSeminorm β G'
          (fun ξ => q (gt836V10FrameMap L p ξ)) ≤
      PaperFormalization.Section3.section3SupNorm G q +
        PaperFormalization.Section3.section3HolderSeminorm β G q := by
  refine add_le_add (iSup_le fun x => ?_) ?_
  · exact le_iSup (fun y : G => ENNReal.ofReal ‖q y‖) ⟨_, hGG x.1 x.2⟩
  · refine gt836_v10_frame_eHolderNorm_le β _ (fun y : G => q y)
      (fun x : G' => (⟨gt836V10FrameMap L p x.1, hGG x.1 x.2⟩ : G)) (fun _ _ => le_rfl) ?_
    intro x y
    rw [Subtype.edist_mk_mk, Subtype.edist_eq]
    exact le_of_eq ((gt836V10FrameMap L p).edist_eq _ _)

/-- The essential sup on `A⁻¹W ∩ B(0, ρ)` of the pulled-back function is at most the one on
`W ∩ T` when `B(p, ρ) ⊆ T`. -/
theorem gt836_v10_frame_eLpNorm_le (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))))
    (f' : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf' : f' =ᵐ[volume.restrict (gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n)))]
      fun ξ => f (gt836V10FrameMap L p ξ))
    (ρ : ℝ) (T : Set (EuclideanSpace ℝ (Fin n))) (hT : Metric.ball p ρ ⊆ T) :
    eLpNorm f' ∞ (volume.restrict
        ((gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball 0 ρ)) ≤
      eLpNorm f ∞ (volume.restrict ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ T)) := by
  have hset : (gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball 0 ρ =
      gt836V10FrameMap L p ⁻¹' ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball p ρ) := by
    rw [Set.preimage_inter, gt836V10FrameMap_preimage_ball]; rfl
  have hmp := (gt836V10FrameMap_measurePreserving L p).restrict_preimage
    (W.isOpen.measurableSet.inter (Metric.isOpen_ball (x := p) (ε := ρ)).measurableSet)
  calc eLpNorm f' ∞ (volume.restrict
        ((gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball 0 ρ))
      = eLpNorm (f ∘ gt836V10FrameMap L p) ∞ (volume.restrict (gt836V10FrameMap L p ⁻¹'
          ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball p ρ))) := by
        rw [← hset]
        exact eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hf')
    _ = eLpNorm f ∞ (volume.restrict ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball p ρ)) :=
        eLpNorm_comp_measurePreserving
          (hf.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)) hmp
    _ ≤ eLpNorm f ∞ (volume.restrict ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ T)) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono (Set.inter_subset_inter_right _ hT) le_rfl)

/-- Back-transport of the `C¹,β` quantity through `A⁻¹` (composition estimate with `L = 1`, `Nχ = 0`). -/
theorem gt836_v10_frame_back (β : ℝ≥0) (hβ : 0 < β) (S' P : Set (EuclideanSpace ℝ (Fin n)))
    (hPS : ∀ x ∈ P, (gt836V10FrameMap L p).symm x ∈ S') (v' : EuclideanSpace ℝ (Fin n) → ℝ)
    (hv' : ∀ x ∈ S', DifferentiableAt ℝ v' x)
    (hv : ∀ x ∈ P, DifferentiableAt ℝ (v' ∘ (gt836V10FrameMap L p).symm) x) :
    PaperFormalization.Section2.section2C1BetaNorm β P ⟨v' ∘ (gt836V10FrameMap L p).symm, hv⟩ ≤
      ENNReal.ofReal 3 * PaperFormalization.Section2.section2C1BetaNorm β S' ⟨v', hv'⟩ := by
  have hfds : fderiv ℝ (gt836V10FrameMap L p).symm = fun _ =>
      ((L.symm : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    funext fun x => (gt836V10FrameMap_symm_hasFDerivAt L p x).fderiv
  have hH : PaperFormalization.Section3.section3HolderSeminorm β P
      (fderiv ℝ (gt836V10FrameMap L p).symm) ≤ ENNReal.ofReal 0 := by
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero]
    unfold PaperFormalization.Section3.section3HolderSeminorm
    rw [hfds]
    exact eHolderNorm_const _ β _
  have h := GT836Bundle.gt836_c1beta_comp n β hβ P S' v' (gt836V10FrameMap L p).symm 1 0 zero_le_one le_rfl
    hPS (fun x _ => (gt836V10FrameMap_symm_hasFDerivAt L p x).differentiableAt)
    (by rw [Real.toNNReal_one]; exact (gt836V10FrameMap L p).symm.isometry.lipschitzWith.lipschitzOnWith)
    (fun x _ => by rw [hfds]; exact gt836V10Frame_norm_le L.symm) hH hv' hv
  have h3 : (1 + 1 + (1 : ℝ) ^ (1 + (β : ℝ)) + 0) = 3 := by rw [Real.one_rpow]; norm_num
  rwa [h3] at h

end

end PaperFormalization.Internal

end
