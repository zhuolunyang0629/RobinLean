module

public import PaperFormalization.Frozen.WeakGradient
import PaperFormalization.Internal.H1Translation
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weak-gradient invariance under rigid motions

Affine isometries preserve local integrability and the weak test-function
identity, with the inverse linear isometry acting on the gradient.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization PaperFormalization.Sobolev
open scoped ContDiff

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

private theorem has_weak_gradient_on_comp_linear_isometry
    {n : ℕ} (R : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) (W U : 𝒪 n)
    (hU : (U : Set (𝔼 n)) = R '' (W : Set (𝔼 n)))
    (f : 𝔼 n → ℝ) (g : 𝔼 n → 𝔼 n)
    (hfg : has_weak_gradient_on U f g) :
    has_weak_gradient_on W (fun x => f (R x)) (fun x => R.symm (g (R x))) := by
  letI : TopologicalSpace (𝔼 n) := PiLp.topologicalSpace 2 (fun _ : Fin n => ℝ)
  have hT : MeasurePreserving R volume volume :=
    LinearIsometryEquiv.measurePreserving R
  have hTemb : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  have hlocal {V : Type} [NormedAddCommGroup V]
      (u : 𝔼 n → V) (hu : LocallyIntegrableOn u (U : Set (𝔼 n)) volume) :
      LocallyIntegrableOn (fun x => u (R x)) (W : Set (𝔼 n)) volume := by
    apply (locallyIntegrableOn_iff W.isOpen.isLocallyClosed).mpr
    intro K hKW hK
    have hRK : R '' K ⊆ (U : Set (𝔼 n)) := by
      rw [hU]
      exact Set.image_mono hKW
    have huK : IntegrableOn u (R '' K) volume :=
      hu.integrableOn_compact_subset hRK (hK.image R.continuous)
    exact (hT.integrableOn_image hTemb).mp huK
  change has_weak_gradient_on W (fun x => f (R x))
    (fun x => R.symm (g (R x)))
  have hlocalG : LocallyIntegrableOn (fun x => g (R x)) (W : Set (𝔼 n)) volume :=
    hlocal (V := 𝔼 n) g hfg.2.1
  have hlocalGrad : LocallyIntegrableOn (fun x => R.symm (g (R x)))
      (W : Set (𝔼 n)) volume := by
    change LocallyIntegrableOn ((R.symm.toContinuousLinearMap) ∘ (fun x => g (R x)))
      (W : Set (𝔼 n)) volume
    exact R.symm.toContinuousLinearMap.locallyIntegrableOn_comp hlocalG
  refine ⟨hlocal f hfg.1, hlocalGrad, ?_⟩
  intro v φ
  have hsupport : tsupport (fun z : 𝔼 n => φ (R.symm z)) ⊆ (U : Set (𝔼 n)) := by
    intro z hz
    have hzφ : R.symm z ∈ tsupport φ :=
      (tsupport_comp_subset_preimage (f := fun w : 𝔼 n => R.symm w)
        φ R.symm.continuous) hz
    rw [hU]
    exact ⟨R.symm z, φ.tsupport_subset hzφ, by simp⟩
  let ψ : TestFunction U ℝ ⊤ :=
    ⟨fun z => φ (R.symm z), φ.contDiff.comp R.symm.contDiff,
      φ.hasCompactSupport.comp_homeomorph R.symm.toHomeomorph, hsupport⟩
  have hψfun : (ψ : 𝔼 n → ℝ) = fun z => φ (R.symm z) := rfl
  have hψderiv (z : 𝔼 n) :
      (TestFunction.lineDerivCLM ℝ (R v) ψ : TestFunction U ℝ ⊤) z =
        (TestFunction.lineDerivCLM ℝ v φ : TestFunction W ℝ ⊤) (R.symm z) := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le ψ le_top,
      TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ le_top, hψfun]
    have hlin (z : 𝔼 n) : fderiv ℝ (fun y : 𝔼 n => R.symm y) z =
        R.symm.toContinuousLinearMap := R.symm.toContinuousLinearMap.hasFDerivAt.fderiv
    have hφdiff : DifferentiableAt ℝ (fun y : 𝔼 n => φ y) (R.symm z) := by
      have hC1 : ContDiff ℝ 1 (fun y : 𝔼 n => φ y) :=
        φ.contDiff.of_le
          (WithTop.coe_le_coe.2 (le_top (a := (1 : ℕ∞))))
      exact hC1.differentiable_one.differentiableAt
    have hRdiff : DifferentiableAt ℝ (fun y : 𝔼 n => R.symm y) z := by
      have hC1 : ContDiff ℝ 1 (fun y : 𝔼 n => R.symm y) :=
        R.symm.contDiff.of_le
          (WithTop.coe_le_coe.2 (le_top (a := (1 : ℕ∞))))
      exact hC1.differentiable_one.differentiableAt
    change (fderiv ℝ (φ ∘ (fun y : 𝔼 n => R.symm y)) z) (R v) =
      (fderiv ℝ φ (R.symm z)) v
    rw [fderiv_comp (f := fun y : 𝔼 n => R.symm y) (g := fun y : 𝔼 n => φ y)
      (x := z) hφdiff hRdiff, hlin]
    simp
  have hleft :
      (∫ x, φ x * inner ℝ v (R.symm (g (R x))) ∂volume) =
        ∫ z, ψ z * inner ℝ (R v) (g z) ∂volume := by
    calc
      (∫ x, φ x * inner ℝ v (R.symm (g (R x))) ∂volume) =
          ∫ x, ψ (R x) * inner ℝ (R v) (g (R x)) ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        have hi : inner ℝ v (R.symm (g (R x))) = inner ℝ (R v) (g (R x)) := by
          calc
            inner ℝ v (R.symm (g (R x))) = inner ℝ (R v) (R (R.symm (g (R x)))) :=
              (R.inner_map_map v (R.symm (g (R x)))).symm
            _ = inner ℝ (R v) (g (R x)) := by simp
        simp only [hψfun, R.symm_apply_apply]
        rw [hi]
      _ = ∫ z, ψ z * inner ℝ (R v) (g z) ∂volume :=
        hT.integral_comp hTemb (fun z => ψ z * inner ℝ (R v) (g z))
  have hright :
      (∫ x, (TestFunction.lineDerivCLM ℝ v φ : TestFunction W ℝ ⊤) x * f (R x) ∂volume) =
        ∫ z, (TestFunction.lineDerivCLM ℝ (R v) ψ : TestFunction U ℝ ⊤) z * f z ∂volume := by
    calc
      (∫ x, (TestFunction.lineDerivCLM ℝ v φ : TestFunction W ℝ ⊤) x * f (R x) ∂volume) =
          ∫ x, (TestFunction.lineDerivCLM ℝ (R v) ψ : TestFunction U ℝ ⊤) (R x) * f (R x) ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [hψderiv, R.symm_apply_apply]
      _ = ∫ z, (TestFunction.lineDerivCLM ℝ (R v) ψ : TestFunction U ℝ ⊤) z * f z ∂volume :=
        hT.integral_comp hTemb
          (fun z => (TestFunction.lineDerivCLM ℝ (R v) ψ : TestFunction U ℝ ⊤) z * f z)
  rw [hleft, hright]
  exact hfg.2.2 (R v) ψ

private theorem has_weak_gradient_on_rigid_forward
    {n : ℕ} (R : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) (a : 𝔼 n) (W W' : 𝒪 n)
    (hW : (W' : Set (𝔼 n)) = (fun x => R x + a) '' (W : Set (𝔼 n)))
    (f : 𝔼 n → ℝ) (g : 𝔼 n → 𝔼 n)
    (hfg : has_weak_gradient_on W' f g) :
    has_weak_gradient_on W (fun x => f (R x + a))
      (fun x => R.symm (g (R x + a))) := by
  let U : 𝒪 n := ⟨{x | x + a ∈ (W' : Set (𝔼 n))}, W'.isOpen.preimage (continuous_id.add_const a)⟩
  have hU : (U : Set (𝔼 n)) = R '' (W : Set (𝔼 n)) := by
    ext z
    constructor
    · intro hz
      change z + a ∈ (W' : Set (𝔼 n)) at hz
      rw [hW] at hz
      rcases hz with ⟨x, hx, hzEq⟩
      have hzx : R x = z := by exact add_right_cancel hzEq
      exact ⟨x, hx, hzx⟩
    · rintro ⟨x, hx, rfl⟩
      change R x + a ∈ (W' : Set (𝔼 n))
      rw [hW]
      exact ⟨x, hx, rfl⟩
  have htr := has_weak_gradient_on_comp_add_right hfg a
  exact has_weak_gradient_on_comp_linear_isometry R W U hU (fun z => f (z + a))
    (fun z => g (z + a)) htr

theorem section2_rigid_weak_gradient : ∀
    (n : ℕ) (R : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) (a : 𝔼 n) (W W' : 𝒪 n),
  (W' : Set (𝔼 n)) = (fun x => R x + a) '' (W : Set (𝔼 n)) →
  ∀ (f : 𝔼 n → ℝ) (g : 𝔼 n → 𝔼 n),
    Sobolev.has_weak_gradient_on W' f g ↔
    Sobolev.has_weak_gradient_on W (fun x => f (R x + a))
      (fun x => R.symm (g (R x + a))) := by
  intro n R a W W' hW f g
  constructor
  · exact has_weak_gradient_on_rigid_forward R a W W' hW f g
  · intro h
    have hWback : (W : Set (𝔼 n)) = (fun y => R.symm y - R.symm a) '' (W' : Set (𝔼 n)) := by
      ext x
      constructor
      · intro hx
        exact ⟨R x + a, by rw [hW]; exact ⟨x, hx, rfl⟩, by simp⟩
      · rintro ⟨y, hy, hyx⟩
        rw [hW] at hy
        rcases hy with ⟨z, hz, hyz⟩
        rw [← hyz] at hyx
        have hxz : x = z := by
          calc
            x = R.symm (R z + a) - R.symm a := hyx.symm
            _ = z := by simp
        simpa [hxz] using hz
    have hinv := has_weak_gradient_on_rigid_forward R.symm (-R.symm a) W' W hWback
      (fun y => f (R y + a)) (fun y => R.symm (g (R y + a))) h
    simpa using hinv

end PaperFormalization.Internal

end
