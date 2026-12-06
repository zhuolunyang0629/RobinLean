module

public import PaperFormalization.Frozen.H1Membership
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Ring

/-!
# Smooth cutoff multiplication

Multiplication by an ambient smooth scalar function obeys the weak-gradient
product rule. A compactly supported smooth multiplier preserves H¹ membership,
using its classical gradient and the original weak-gradient witness.
-/

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Sobolev
open scoped ContDiff

namespace PaperFormalization.Internal

/-- The weak-gradient product rule for an ambient smooth scalar multiplier. -/
theorem has_weak_gradient_on_mul_contDiff
    {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : has_weak_gradient_on Ω f g) (hχ : ContDiff ℝ ∞ χ) :
    has_weak_gradient_on Ω (fun x => χ x * f x)
      (fun x => χ x • g x + f x • gradient χ x) := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hgrad_cont : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hχ1.continuous_fderiv one_ne_zero)
  have hs : IsLocallyClosed (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    Ω.isOpen.isLocallyClosed
  have hχf : LocallyIntegrableOn (fun x => χ x * f x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    hfg.1.continuousOn_mul hχ.continuous.continuousOn hs
  have hχg : LocallyIntegrableOn (fun x => χ x • g x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    LocallyIntegrableOn.continuousOn_smul hs hfg.2.1 hχ.continuous.continuousOn
  have hfgrad : LocallyIntegrableOn (fun x => f x • gradient χ x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    LocallyIntegrableOn.smul_continuousOn hs hfg.1 hgrad_cont.continuousOn
  refine ⟨hχf, hχg.add hfgrad, ?_⟩
  intro v φ
  let ψ : TestFunction Ω ℝ ⊤ :=
    TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) hχ φ
  have hψ : (ψ : EuclideanSpace ℝ (Fin d) → ℝ) = fun x => φ x * χ x :=
    TestFunction.bilinLeftCLM_apply (ContinuousLinearMap.mul ℝ ℝ) hχ φ
  have hφderiv (x : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤) x =
        fderiv ℝ φ x v := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ le_top]
  have hφdiff : Differentiable ℝ φ := (φ.contDiff.of_le (by simp)).differentiable_one
  have hψderiv (x : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ v ψ : TestFunction Ω ℝ ⊤) x =
        φ x * fderiv ℝ χ x v + χ x * fderiv ℝ φ x v := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le ψ le_top, hψ,
      fderiv_fun_mul (hφdiff x) (hχ1.differentiable_one x)]
    rfl
  let A : EuclideanSpace ℝ (Fin d) → ℝ := fun x => φ x * χ x * inner ℝ v (g x)
  let B : EuclideanSpace ℝ (Fin d) → ℝ := fun x => φ x * f x * fderiv ℝ χ x v
  let C : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤) x * χ x * f x
  have hpair : LocallyIntegrableOn (fun x => inner ℝ v (χ x • g x))
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
    simpa only [Function.comp_def, innerSL_apply_apply] using
      (innerSL ℝ v).locallyIntegrableOn_comp hχg
  have hA : Integrable A volume := by
    simpa only [A, smul_eq_mul, inner_smul_right, mul_assoc] using
      φ.integrable_smul hpair
  have hdir_cont : Continuous (fun x => fderiv ℝ χ x v) :=
    (hχ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hfdχ : LocallyIntegrableOn (fun x => f x * fderiv ℝ χ x v)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    hfg.1.mul_continuousOn hdir_cont.continuousOn hs
  have hB : Integrable B volume := by
    simpa only [B, smul_eq_mul, mul_assoc] using φ.integrable_smul hfdχ
  have hC : Integrable C volume := by
    simpa only [C, smul_eq_mul, mul_assoc] using
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤).integrable_smul hχf
  have hψA (x : EuclideanSpace ℝ (Fin d)) : ψ x * inner ℝ v (g x) = A x := by
    rw [congrFun hψ x]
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
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤) x * (χ x * f x) = C x := by
    dsimp only [C]
    ring
  simp only [htarget, htarget_right, integral_add hA hB]
  rw [hparts]
  ring

/-- Multiplying an H¹ function by an ambient smooth compactly supported scalar
function preserves H¹, with the explicit weak-gradient product-rule witness. -/
theorem mem_h1_on_mul_contDiff_of_hasCompactSupport
    {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : mem_h1_on Ω f) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) :
    mem_h1_on Ω (fun x => χ x * f x) := by
  obtain ⟨hflp, g, hglp, hfg⟩ := hf
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hgrad_cont : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hχ1.continuous_fderiv one_ne_zero)
  have hgrad_compact : HasCompactSupport (gradient χ) :=
    (hcχ.fderiv ℝ).comp_left
      (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)
  have hχtop : MemLp χ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hχ.continuous.memLp_top_of_hasCompactSupport hcχ _
  have hgradtop : MemLp (gradient χ) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hgrad_cont.memLp_top_of_hasCompactSupport hgrad_compact _
  have hχflp : MemLp (fun x => χ x * f x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hχtop.mul hflp
  have hχglp : MemLp (fun x => χ x • g x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hχtop.smul hglp
  have hfgradlp : MemLp (fun x => f x • gradient χ x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hflp.smul hgradtop
  exact ⟨hχflp, (fun x => χ x • g x + f x • gradient χ x),
    hχglp.add hfgradlp, has_weak_gradient_on_mul_contDiff hfg hχ⟩

end PaperFormalization.Internal

end
