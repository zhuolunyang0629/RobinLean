module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
import PaperFormalization.Internal.H1Cutoff
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Interior cutoff extension of weak gradients

A smooth compactly supported multiplier whose support lies inside the open
domain gives a whole-space weak-gradient identity. This supplies an interior
localization step; it does not assert density or extension across the boundary.
-/

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Sobolev
open scoped ContDiff

namespace PaperFormalization.Internal

/-- An interior smooth cutoff gives a weak gradient on the whole ambient space,
with the explicit product-rule vector field. -/
theorem has_weak_gradient_on_univ_mul_contDiff_of_tsupport_subset
    {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : has_weak_gradient_on Ω f g) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ χ x * f x)
      (fun x ↦ χ x • g x + f x • gradient χ x) := by
  classical
  let χt : TestFunction Ω ℝ ⊤ := ⟨χ, hχ, hcχ, hsχ⟩
  have hχt : (χt : EuclideanSpace ℝ (Fin d) → ℝ) = χ := rfl
  have hχf : Integrable (fun x ↦ χ x * f x) volume := by
    simpa only [hχt, smul_eq_mul] using χt.integrable_smul hfg.1
  have hχg : Integrable (fun x ↦ χ x • g x) volume := by
    simpa only [hχt] using χt.integrable_smul hfg.2.1
  have hgrad_support : tsupport (gradient χ) ⊆ tsupport χ := by
    change tsupport
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ χ) ⊆
        tsupport χ
    exact (tsupport_comp_subset
      (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)
      (fderiv ℝ χ)).trans (tsupport_fderiv_subset ℝ)
  have hG_support :
      Function.support (fun x ↦ χ x • g x + f x • gradient χ x) ⊆ tsupport χ := by
    intro x hx
    by_contra hxχ
    have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hxχ
    have hgx : gradient χ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hxg ↦ hxχ (hgrad_support hxg))
    exact hx (by simp only [hχx, hgx, zero_smul, smul_zero, add_zero])
  have hprod := has_weak_gradient_on_mul_contDiff hfg hχ
  have hG : Integrable (fun x ↦ χ x • g x + f x • gradient χ x) volume :=
    (integrableOn_iff_integrable_of_support_subset hG_support).mp
      (hprod.2.1.integrableOn_compact_subset hsχ hcχ)
  refine ⟨hχf.locallyIntegrable.locallyIntegrableOn _,
    hG.locallyIntegrable.locallyIntegrableOn _, ?_⟩
  intro v φ
  let ψ : TestFunction Ω ℝ ⊤ :=
    TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) φ.contDiff χt
  have hψ : (ψ : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦ χ x * φ x :=
    TestFunction.bilinLeftCLM_apply (ContinuousLinearMap.mul ℝ ℝ) φ.contDiff χt
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hφdiff : Differentiable ℝ φ := (φ.contDiff.of_le (by simp)).differentiable_one
  have hφderiv (x : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction ⊤ ℝ ⊤) x =
        fderiv ℝ φ x v := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ le_top]
  have hχderiv (x : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ v χt : TestFunction Ω ℝ ⊤) x =
        fderiv ℝ χ x v := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le χt le_top, hχt]
  have hψderiv (x : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ v ψ : TestFunction Ω ℝ ⊤) x =
        χ x * fderiv ℝ φ x v + φ x * fderiv ℝ χ x v := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le ψ le_top, hψ,
      fderiv_fun_mul (hχ1.differentiable_one x) (hφdiff x)]
    rfl
  let A : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ x * χ x * inner ℝ v (g x)
  let B : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ x * f x * fderiv ℝ χ x v
  let C : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (TestFunction.lineDerivCLM ℝ v φ : TestFunction ⊤ ℝ ⊤) x * χ x * f x
  have hpair : LocallyIntegrableOn (fun x ↦ inner ℝ v (χ x • g x))
      Set.univ volume := by
    simpa only [Function.comp_def, innerSL_apply_apply] using
      (innerSL ℝ v).locallyIntegrableOn_comp
        (hχg.locallyIntegrable.locallyIntegrableOn Set.univ)
  have hA : Integrable A volume := by
    simpa only [A, smul_eq_mul, inner_smul_right, mul_assoc] using
      φ.integrable_smul hpair
  have hfdχ : Integrable (fun x ↦ f x * fderiv ℝ χ x v) volume := by
    simpa only [smul_eq_mul, hχderiv, mul_comm] using
      (TestFunction.lineDerivCLM ℝ v χt : TestFunction Ω ℝ ⊤).integrable_smul hfg.1
  have hB : Integrable B volume := by
    simpa only [B, smul_eq_mul, mul_assoc] using
      φ.integrable_smul (hfdχ.locallyIntegrable.locallyIntegrableOn Set.univ)
  have hC : Integrable C volume := by
    simpa only [C, smul_eq_mul, mul_assoc] using
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction ⊤ ℝ ⊤).integrable_smul
        (hχf.locallyIntegrable.locallyIntegrableOn Set.univ)
  have hψA (x : EuclideanSpace ℝ (Fin d)) : ψ x * inner ℝ v (g x) = A x := by
    rw [congrFun hψ x]
    dsimp only [A]
    ring
  have hψBC (x : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ v ψ : TestFunction Ω ℝ ⊤) x * f x = B x + C x := by
    dsimp only [B, C]
    rw [hψderiv, hφderiv]
    ring
  have hparts : (∫ x, A x ∂volume) =
      -((∫ x, B x ∂volume) + (∫ x, C x ∂volume)) := by
    simpa only [hψA, hψBC, integral_add hB hC] using hfg.2.2 v ψ
  have hgrad (x : EuclideanSpace ℝ (Fin d)) :
      inner ℝ v (gradient χ x) = fderiv ℝ χ x v := by
    rw [real_inner_comm, inner_gradient_left]
  have htarget (x : EuclideanSpace ℝ (Fin d)) :
      φ x * inner ℝ v (χ x • g x + f x • gradient χ x) = A x + B x := by
    dsimp only [A, B]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hgrad]
    ring
  have htarget_right (x : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction ⊤ ℝ ⊤) x * (χ x * f x) = C x := by
    dsimp only [C]
    ring
  simp only [htarget, htarget_right, integral_add hA hB]
  rw [hparts]
  ring

end PaperFormalization.Internal

end
