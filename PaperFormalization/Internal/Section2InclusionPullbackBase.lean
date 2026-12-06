module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Internal.Section2RigidMeasures
public import PaperFormalization.Internal.Section2RegRigidCalculusWeakGradient
import PaperFormalization.Internal.WeakGradientBasic

/-! # Fixed-shape pullback: measure, derivative and H¹ transport helpers

Rigid placement `x ↦ R x + a` is measure preserving for the volume and frontier measures, and
transports `H¹` elements (with the gradient rotated by `R.symm`) from `D` back to `B`. -/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

theorem section2_pullback_measure_preserving {n : ℕ} (R : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) (a : 𝔼 n) (B D : 𝒪 n)
    (h : (D : Set (𝔼 n)) = (fun x => R x + a) '' (B : Set (𝔼 n))) :
    MeasurePreserving (fun x => R x + a) (volume.restrict (B : Set (𝔼 n)))
      (volume.restrict (D : Set (𝔼 n))) ∧
    MeasurePreserving (fun x => R x + a) (RigidSigma B) (RigidSigma D) := by
  obtain ⟨h1, h2⟩ := section2_rigid_measures n R a B D h
  have hm : Measurable (fun x : 𝔼 n => R x + a) :=
    (R.continuous.add continuous_const).measurable
  exact ⟨⟨hm, h1⟩, ⟨hm, h2⟩⟩

theorem section2_pullback_embedding {n : ℕ} (R : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) (a : 𝔼 n) :
    MeasurableEmbedding (fun x : 𝔼 n => R x + a) := by
  have hfun : (rigidPlacementIso R a : RigidE n → RigidE n) = fun x => R x + a := by
    funext x
    exact rigidPlacementIso_apply R a x
  rw [← hfun]
  exact (rigidPlacementIso R a).toHomeomorph.measurableEmbedding

theorem section2_pullback_fderiv {n : ℕ} (R : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) (a : 𝔼 n) (ψ : 𝔼 n → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (x w : 𝔼 n) :
    fderiv ℝ (fun y => ψ (R.symm (y - a))) (R x + a) w = fderiv ℝ ψ x (R.symm w) := by
  have hψd : DifferentiableAt ℝ ψ x := (hψ.differentiable (by simp)).differentiableAt
  have hsub : HasFDerivAt (fun y : 𝔼 n => y - a) (ContinuousLinearMap.id ℝ (𝔼 n)) (R x + a) :=
    (hasFDerivAt_id (R x + a)).sub_const a
  have hL : HasFDerivAt (R.symm.toContinuousLinearMap) R.symm.toContinuousLinearMap
      ((R x + a) - a) := R.symm.toContinuousLinearMap.hasFDerivAt
  have hlin := hL.comp (R x + a) hsub
  have hψ' : HasFDerivAt ψ (fderiv ℝ ψ x)
      (R.symm.toContinuousLinearMap (((R x + a) - a))) := by
    simpa using hψd.hasFDerivAt
  have hall := hψ'.comp (R x + a) hlin
  have e : fderiv ℝ (fun y => ψ (R.symm (y - a))) (R x + a) =
      (fderiv ℝ ψ x).comp R.symm.toContinuousLinearMap := hall.fderiv
  rw [e]
  rfl

theorem section2_fixed_shape_pullback_h1 {n : ℕ} (R : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) (a : 𝔼 n) (B D : 𝒪 n)
    (hD : (D : Set (𝔼 n)) = (fun x => R x + a) '' (B : Set (𝔼 n)))
    (u : ↥(Sobolev.h1_subspace D)) :
    ∃ uB : ↥(Sobolev.h1_subspace B),
    (uB.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict (B : Set (𝔼 n))]
      (fun x => u.val.fst (R x + a)) ∧
    (uB.val.snd : 𝔼 n → 𝔼 n) =ᵐ[volume.restrict (B : Set (𝔼 n))]
      (fun x => R.symm (u.val.snd (R x + a))) := by
  obtain ⟨hvol, -⟩ := section2_pullback_measure_preserving R a B D hD
  have hw : has_weak_gradient_on B (fun x => u.val.fst (R x + a))
      (fun x => R.symm (u.val.snd (R x + a))) :=
    (section2_rigid_weak_gradient n R a B D hD _ _).mp u.property
  have hf : MemLp (fun x => u.val.fst (R x + a)) 2 (volume.restrict (B : Set (𝔼 n))) :=
    (Lp.memLp u.val.fst).comp_measurePreserving hvol
  have hg : MemLp (fun x => R.symm (u.val.snd (R x + a))) 2
      (volume.restrict (B : Set (𝔼 n))) :=
    (R.symm.toContinuousLinearMap.comp_memLp' ((Lp.memLp u.val.snd).comp_measurePreserving hvol))
  refine ⟨⟨WithLp.toLp 2 (hf.toLp _, hg.toLp _), ?_⟩, hf.coeFn_toLp, hg.coeFn_toLp⟩
  change has_weak_gradient_on B (hf.toLp _) (hg.toLp _)
  exact (has_weak_gradient_on_congr_ae hf.coeFn_toLp hg.coeFn_toLp).mpr hw

end PaperFormalization.Internal

end
