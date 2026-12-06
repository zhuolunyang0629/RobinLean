module

public import PaperFormalization.Internal.Section2MatrixHolderDefs
public import PaperFormalization.Internal.Section2RigidBase
import PaperFormalization.Internal.Section2InclusionPullbackBase
import PaperFormalization.Internal.Section2RigidHolder
import PaperFormalization.Internal.Section2RigidSets
import PaperFormalization.Internal.Section2MatrixCaccioppoliCutoff
import PaperFormalization.Internal.Section2RegRigidCalculusWeakGradient

/-! # Matrix Hölder estimate (GT 8.36 route): translation invariance of the shape predicates

The fixed-shape Dong–Li gradient bound and the Morrey bound of a shape `K` hold with the same constant for every
translate `K + c` (pull back along `x ↦ x + c`, the rigid placement with `R = id`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

theorem section2_matrix_translate_measures {n : ℕ} (c : 𝔼 n) (K K' : 𝒪 n)
    (h : (K' : Set (𝔼 n)) = (fun x => x + c) '' (K : Set (𝔼 n))) :
    MeasurePreserving (fun x => x + c) (volume.restrict (K : Set (𝔼 n)))
      (volume.restrict (K' : Set (𝔼 n))) ∧
    MeasurePreserving (fun x => x + c) (RigidSigma K) (RigidSigma K') ∧
    MeasurableEmbedding (fun x : 𝔼 n => x + c) := by
  have h' := section2_pullback_measure_preserving (LinearIsometryEquiv.refl ℝ (𝔼 n)) c K K'
    (by simp only [LinearIsometryEquiv.coe_refl, id_eq]; exact h)
  have he := section2_pullback_embedding (LinearIsometryEquiv.refl ℝ (𝔼 n)) c
  simp only [LinearIsometryEquiv.coe_refl, id_eq] at h' he
  exact ⟨h'.1, h'.2, he⟩

/-- The fixed-shape Dong–Li gradient bound is translation invariant. -/
theorem section2_matrix_e1_grad_bound_translate {n : ℕ} {p N : ℝ} {K K' : 𝒪 n} (c : 𝔼 n)
    (hK' : (K' : Set (𝔼 n)) = (fun x => x + c) '' (K : Set (𝔼 n)))
    (h : section2_matrix_e1_grad_bound n p K N) : section2_matrix_e1_grad_bound n p K' N := by
  intro v F g ℓ hF hg hℓ hid
  obtain ⟨hvol, hsurf, hemb⟩ := section2_matrix_translate_measures c K K' hK'
  obtain ⟨vB, -, hgB0⟩ := section2_fixed_shape_pullback_h1 (LinearIsometryEquiv.refl ℝ (𝔼 n)) c K K'
    (by simp only [LinearIsometryEquiv.coe_refl, id_eq]; exact hK') v
  have hsymm : ∀ (y : 𝔼 n), (LinearIsometryEquiv.refl ℝ (𝔼 n)).symm y = y := fun y => by
    first
    | rfl
    | simpa using (LinearIsometryEquiv.refl ℝ (𝔼 n)).apply_symm_apply y
  simp only [hsymm, LinearIsometryEquiv.coe_refl, id_eq] at hgB0
  have hgB : (vB.val.snd : 𝔼 n → 𝔼 n) =ᵐ[volume.restrict (K : Set (𝔼 n))]
      fun x => (v.val.snd : 𝔼 n → 𝔼 n) (x + c) := hgB0
  have hFB : MemLp (fun x => F (x + c)) (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) :=
    hF.comp_measurePreserving hvol
  have hgB' : MemLp (fun x => g (x + c)) (ENNReal.ofReal (p * n / (p + n)))
      (volume.restrict (K : Set (𝔼 n))) := hg.comp_measurePreserving hvol
  have hℓB : MemLp (fun x => ℓ (x + c)) ∞ (RigidSigma K) := hℓ.comp_measurePreserving hsurf
  have hidB : ∀ ψ : 𝔼 n → ℝ, ContDiff ℝ ∞ ψ →
      (∫ x, inner ℝ (vB.val.snd x) (gradient ψ x) ∂volume.restrict (K : Set (𝔼 n))) =
        (∫ x, inner ℝ (F (x + c)) (gradient ψ x) ∂volume.restrict (K : Set (𝔼 n))) +
        (∫ x, g (x + c) * ψ x ∂volume.restrict (K : Set (𝔼 n))) +
        ∫ x, ℓ (x + c) * ψ x ∂RigidSigma K := by
    intro ψ hψ
    have hψ' : ContDiff ℝ ∞ (fun y => ψ (y - c)) := hψ.comp (contDiff_id.sub contDiff_const)
    have hgrad : ∀ x, gradient (fun y => ψ (y - c)) (x + c) = gradient ψ x := by
      intro x
      rw [section2_matrix_caccioppoli_gradient_translate, add_sub_cancel_right]
    have e := hid _ hψ'
    have h0 : (∫ x, inner ℝ (vB.val.snd x) (gradient ψ x) ∂volume.restrict (K : Set (𝔼 n))) =
        ∫ y, inner ℝ (v.val.snd y) (gradient (fun y => ψ (y - c)) y)
          ∂volume.restrict (K' : Set (𝔼 n)) := by
      rw [← hvol.integral_comp hemb]
      apply integral_congr_ae
      filter_upwards [hgB] with x hx
      rw [hx, hgrad]
    have h1 : (∫ x, inner ℝ (F (x + c)) (gradient ψ x) ∂volume.restrict (K : Set (𝔼 n))) =
        ∫ y, inner ℝ (F y) (gradient (fun y => ψ (y - c)) y) ∂volume.restrict (K' : Set (𝔼 n)) := by
      rw [← hvol.integral_comp hemb]
      simp only [hgrad]
    have h2 : (∫ x, g (x + c) * ψ x ∂volume.restrict (K : Set (𝔼 n))) =
        ∫ y, g y * (fun y => ψ (y - c)) y ∂volume.restrict (K' : Set (𝔼 n)) := by
      rw [← hvol.integral_comp hemb]
      simp only [add_sub_cancel_right]
    have h3 : (∫ x, ℓ (x + c) * ψ x ∂RigidSigma K) =
        ∫ y, ℓ y * (fun y => ψ (y - c)) y ∂RigidSigma K' := by
      rw [← hsurf.integral_comp hemb]
      simp only [add_sub_cancel_right]
    rw [h0, h1, h2, h3]
    exact e
  obtain ⟨hm, hb⟩ := h vB _ _ _ hFB hgB' hℓB hidB
  have hcomp : eLpNorm (v.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p) (volume.restrict (K' : Set (𝔼 n))) =
      eLpNorm (vB.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) := by
    rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hvol]
    exact eLpNorm_congr_ae hgB.symm
  have hFn : eLpNorm (fun x => F (x + c)) (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) =
      eLpNorm F (ENNReal.ofReal p) (volume.restrict (K' : Set (𝔼 n))) :=
    eLpNorm_comp_measurePreserving hF.aestronglyMeasurable hvol
  have hgn : eLpNorm (fun x => g (x + c)) (ENNReal.ofReal (p * n / (p + n)))
      (volume.restrict (K : Set (𝔼 n))) =
      eLpNorm g (ENNReal.ofReal (p * n / (p + n))) (volume.restrict (K' : Set (𝔼 n))) :=
    eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hvol
  have hℓn : eLpNorm (fun x => ℓ (x + c)) ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict (frontier (K : Set (𝔼 n)))) =
      eLpNorm ℓ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (K' : Set (𝔼 n)))) :=
    eLpNorm_comp_measurePreserving hℓ.aestronglyMeasurable hsurf
  refine ⟨?_, ?_⟩
  · rw [memLp_iff, hcomp]
    exact hm
  · rw [hcomp]
    refine hb.trans (le_of_eq ?_)
    rw [hFn, hgn, hℓn]

/-- The Morrey bound is translation invariant. -/
theorem section2_matrix_morrey_bound_translate {n : ℕ} {β : ℝ≥0} {C : ℝ} {K K' : 𝒪 n} (c : 𝔼 n)
    (hK' : (K' : Set (𝔼 n)) = (fun x => x + c) '' (K : Set (𝔼 n)))
    (h : section2_matrix_morrey_bound n β K C) : section2_matrix_morrey_bound n β K' C := by
  intro u g hw hu hg
  obtain ⟨hvol, -, -⟩ := section2_matrix_translate_measures c K K' hK'
  have hK : (K : Set (𝔼 n)) = (fun x => x + -c) '' (K' : Set (𝔼 n)) := by
    rw [hK', Set.image_image]
    simp
  obtain ⟨hinv, -, -⟩ := section2_matrix_translate_measures (-c) K' K hK
  have hwB : has_weak_gradient_on K (fun x => u (x + c)) (fun x => g (x + c)) := by
    have h' := (section2_rigid_weak_gradient n (LinearIsometryEquiv.refl ℝ (𝔼 n)) c K K'
      (by simp only [LinearIsometryEquiv.coe_refl, id_eq]; exact hK') u g).mp hw
    have hsymm : ∀ (y : 𝔼 n), (LinearIsometryEquiv.refl ℝ (𝔼 n)).symm y = y := fun y => by
      first
      | rfl
      | simpa using (LinearIsometryEquiv.refl ℝ (𝔼 n)).apply_symm_apply y
    simp only [hsymm, LinearIsometryEquiv.coe_refl, id_eq] at h'
    exact h'
  obtain ⟨w, hwc, hwae, hwb⟩ := h _ _ hwB (hu.comp_measurePreserving hvol)
    (hg.comp_measurePreserving hvol)
  have hcl : closure (K' : Set (𝔼 n)) = (fun x => x + c) '' closure (K : Set (𝔼 n)) := by
    have h' := (section2_rigid_sets n (LinearIsometryEquiv.refl ℝ (𝔼 n)) c K).1
    simp only [LinearIsometryEquiv.coe_refl, id_eq] at h'
    rw [hK', h']
  refine ⟨fun y => w (y + -c), ?_, ?_, ?_⟩
  · refine hwc.comp (continuous_id.add continuous_const).continuousOn ?_
    intro y hy
    rw [hcl] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa using hx
  · have h' := hinv.quasiMeasurePreserving.ae_eq_comp hwae
    filter_upwards [h'] with y hy
    simpa using hy
  · have hH := section2_rigid_holder n β (LinearIsometryEquiv.refl ℝ (𝔼 n)) c
      (closure (K : Set (𝔼 n))) (fun y => w (y + -c))
    simp only [LinearIsometryEquiv.coe_refl, id_eq, add_neg_cancel_right] at hH
    rw [hcl, hH.1, hH.2, ← eLpNorm_comp_measurePreserving hu.aestronglyMeasurable hvol,
      ← eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hvol]
    exact hwb

end PaperFormalization.Internal

end
