module

public import PaperFormalization.Internal.GT836ConormalFrameAffine
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Internal.WeakGradientComp
public import PaperFormalization.Internal.WeakGradientBasic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support

/-! # Conormal frame transport: H¹ and the conormal test identity under `A ξ = p + L ξ`

`u' = u ∘ A` with gradient `L⁻¹ (∇u ∘ A)` lies in `H¹(A⁻¹W)` (`has_weak_gradient_on_comp_diffeo`);
the test identity transports because `A` preserves volume and `μHE[d]` and `frontier (A⁻¹W) = A⁻¹ frontier W`. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

section
variable {n : ℕ} (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
  (p : EuclideanSpace ℝ (Fin n))

/-- H¹ transport through the affine isometry `A ξ = p + L ξ`. -/
theorem gt836_v10_frame_h1 (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (u : ↥(Sobolev.h1_subspace W)) :
    ∃ u' : ↥(Sobolev.h1_subspace (gt836V10FrameOpens L p W)),
      (u'.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
          (gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n)))]
        (fun ξ => u.val.fst (gt836V10FrameMap L p ξ)) ∧
      (u'.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict
          (gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n)))]
        (fun ξ => L.symm (u.val.snd (gt836V10FrameMap L p ξ))) := by
  have hfd : ∀ ξ, fderiv ℝ (gt836V10FrameMap L p) ξ =
      ((L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun ξ => (gt836V10FrameMap_hasFDerivAt L p ξ).fderiv
  have hfds : ∀ x, fderiv ℝ (gt836V10FrameMap L p).symm x =
      ((L.symm : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun x => (gt836V10FrameMap_symm_hasFDerivAt L p x).fderiv
  obtain ⟨h1, h2, h3⟩ := has_weak_gradient_on_comp_diffeo W (gt836V10FrameOpens L p W)
    (gt836V10FrameMap L p) (gt836V10FrameMap L p).symm
    (fun ξ hξ => hξ)
    (fun x hx => by
      change gt836V10FrameMap L p ((gt836V10FrameMap L p).symm x) ∈ (W : Set _)
      rw [IsometryEquiv.apply_symm_apply]; exact hx)
    (fun ξ _ => (gt836V10FrameMap L p).symm_apply_apply ξ)
    (fun x _ => (gt836V10FrameMap L p).apply_symm_apply x)
    (gt836V10FrameMap_contDiff L p).contDiffOn (gt836V10FrameMap_symm_contDiff L p).contDiffOn 1
    (fun ξ _ => by rw [hfd]; exact gt836V10Frame_norm_le L)
    (fun x _ => by rw [hfds]; exact gt836V10Frame_norm_le L.symm)
    (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ)
    (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Lp.memLp _) (Lp.memLp _) u.property
  refine ⟨⟨WithLp.toLp 2 (h1.toLp _, h2.toLp _), ?_⟩, ?_, ?_⟩
  · change Sobolev.has_weak_gradient_on (gt836V10FrameOpens L p W) (h1.toLp _) (h2.toLp _)
    exact (has_weak_gradient_on_congr_ae h1.coeFn_toLp h2.coeFn_toLp).mpr h3
  · exact h1.coeFn_toLp
  · refine h2.coeFn_toLp.trans (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [hfd]
    rw [LinearIsometryEquiv.adjoint_eq_symm]
    rfl

/-- Transport of the conormal test identity through `A ξ = p + L ξ`. -/
theorem gt836_v10_frame_identity (d : ℕ) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (U V : Set (EuclideanSpace ℝ (Fin n))) (hUV : ∀ ξ ∈ V, gt836V10FrameMap L p ξ ∈ U)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (hid : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U →
      (∫ x, inner ℝ (g x) (gradient ψ x) ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) =
        ∫ x, q x * ψ x ∂(Measure.euclideanHausdorffMeasure d :
          Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n)))))
    (g' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hg' : g' =ᵐ[volume.restrict (gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n)))]
      fun ξ => L.symm (g (gt836V10FrameMap L p ξ))) :
    ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
      (∫ ξ, inner ℝ (g' ξ) (gradient ψ ξ) ∂volume.restrict
          (gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n)))) =
        ∫ ξ, q (gt836V10FrameMap L p ξ) * ψ ξ ∂(Measure.euclideanHausdorffMeasure d :
          Measure (EuclideanSpace ℝ (Fin n))).restrict
            (frontier (gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n)))) := by
  intro ψ hψ hψc hψs
  set A := gt836V10FrameMap L p with hA
  set φ : EuclideanSpace ℝ (Fin n) → ℝ := ψ ∘ A.symm with hφ
  have hφC : ContDiff ℝ ∞ φ := hψ.comp (gt836V10FrameMap_symm_contDiff L p)
  have hφc : HasCompactSupport φ := hψc.comp_homeomorph A.symm.toHomeomorph
  have hφs : tsupport φ ⊆ U := by
    intro x hx
    have hx' : x ∈ A.symm.toHomeomorph ⁻¹' tsupport ψ := by
      rw [← tsupport_comp_eq_preimage]; exact hx
    have := hUV _ (hψs hx')
    simpa using this
  have key := hid φ hφC hφc hφs
  have hgrad : ∀ ξ, inner ℝ (L.symm (g (A ξ))) (gradient ψ ξ) =
      inner ℝ (g (A ξ)) (gradient φ (A ξ)) := by
    intro ξ
    rw [real_inner_comm, inner_gradient_left, real_inner_comm, inner_gradient_left]
    have h1 : HasFDerivAt ψ (fderiv ℝ ψ ξ) (A.symm (A ξ)) := by
      rw [A.symm_apply_apply]
      exact ((hψ.differentiable (by simp)) ξ).hasFDerivAt
    rw [(h1.comp (A ξ) (gt836V10FrameMap_symm_hasFDerivAt L p (A ξ))).fderiv]
    rfl
  have hmpW := (gt836V10FrameMap_measurePreserving L p).restrict_preimage W.isOpen.measurableSet
  have hmpS := (A.measurePreserving_euclideanHausdorffMeasure d).restrict_preimage
    (isClosed_frontier (s := (W : Set (EuclideanSpace ℝ (Fin n))))).measurableSet
  have hemb : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
  have hfr : frontier (gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n))) =
      A ⁻¹' frontier (W : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [gt836V10FrameOpens_coe]
    exact (A.toHomeomorph.preimage_frontier _).symm
  calc (∫ ξ, inner ℝ (g' ξ) (gradient ψ ξ) ∂volume.restrict
          (gt836V10FrameOpens L p W : Set (EuclideanSpace ℝ (Fin n))))
      = ∫ ξ, inner ℝ (g (A ξ)) (gradient φ (A ξ)) ∂volume.restrict
          (A ⁻¹' (W : Set (EuclideanSpace ℝ (Fin n)))) := by
        refine integral_congr_ae ?_
        filter_upwards [hg'] with ξ hξ
        rw [hξ, hgrad]
    _ = ∫ x, inner ℝ (g x) (gradient φ x) ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))) :=
        hmpW.integral_comp hemb (fun x => inner ℝ (g x) (gradient φ x))
    _ = _ := key
    _ = ∫ ξ, q (A ξ) * φ (A ξ) ∂(Measure.euclideanHausdorffMeasure d :
          Measure (EuclideanSpace ℝ (Fin n))).restrict
            (A ⁻¹' frontier (W : Set (EuclideanSpace ℝ (Fin n)))) :=
        (hmpS.integral_comp hemb (fun x => q x * φ x)).symm
    _ = _ := by
        rw [hfr]
        congr 1
        funext ξ
        simp [hφ]

end

end PaperFormalization.Internal

end
