module

public import PaperFormalization.Frozen.WeakGradient
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Basic properties of weak gradients

The defining test products are integrable. The weak-gradient relation depends
only on the function and vector-field classes almost everywhere on the domain,
and the gradient is unique in that sense. Exterior representatives are unrestricted.
-/

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

variable {d : ℕ}
variable {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
variable {f f' : EuclideanSpace ℝ (Fin d) → ℝ}
variable {g g' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Both products in the weak-gradient identity are genuinely integrable. -/
theorem integrable_test_products_of_has_weak_gradient_on
    (h : has_weak_gradient_on Ω f g)
    (v : EuclideanSpace ℝ (Fin d)) (φ : TestFunction Ω ℝ ⊤) :
    Integrable (fun x => φ x * inner ℝ v (g x)) volume ∧
    Integrable (fun x =>
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤) x * f x) volume := by
  have hg : LocallyIntegrableOn (fun x => inner ℝ v (g x)) Ω volume := by
    simpa only [Function.comp_def, innerSL_apply_apply] using
      (innerSL ℝ v).locallyIntegrableOn_comp h.2.1
  constructor
  · simpa only [smul_eq_mul] using φ.integrable_smul hg
  · simpa only [smul_eq_mul] using
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤).integrable_smul h.1

/-- Changing either representative almost everywhere on the domain preserves
its weak-gradient relation; no values outside the domain are constrained. -/
theorem has_weak_gradient_on_congr_ae
    (hf : f =ᵐ[volume.restrict Ω] f') (hg : g =ᵐ[volume.restrict Ω] g') :
    has_weak_gradient_on Ω f g ↔ has_weak_gradient_on Ω f' g' := by
  have transport
      {u u' : EuclideanSpace ℝ (Fin d) → ℝ}
      {w w' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      (hu : u =ᵐ[volume.restrict Ω] u') (hw : w =ᵐ[volume.restrict Ω] w')
      (huw : has_weak_gradient_on Ω u w) : has_weak_gradient_on Ω u' w' := by
    refine ⟨huw.1.congr hu, huw.2.1.congr hw, ?_⟩
    intro v φ
    let ψ : TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ v φ
    have hleft : (fun x => φ x * inner ℝ v (w x)) =ᵐ[volume]
        (fun x => φ x * inner ℝ v (w' x)) := by
      filter_upwards [ae_imp_of_ae_restrict hw] with x hx
      by_cases hxΩ : x ∈ Ω
      · rw [hx hxΩ]
      · simp only [φ.zero_on_compl hxΩ, Pi.zero_apply, zero_mul]
    have hright : (fun x => ψ x * u x) =ᵐ[volume]
        (fun x => ψ x * u' x) := by
      filter_upwards [ae_imp_of_ae_restrict hu] with x hx
      by_cases hxΩ : x ∈ Ω
      · rw [hx hxΩ]
      · simp only [ψ.zero_on_compl hxΩ, Pi.zero_apply, zero_mul]
    calc
      (∫ x, φ x * inner ℝ v (w' x) ∂volume) =
          ∫ x, φ x * inner ℝ v (w x) ∂volume := (integral_congr_ae hleft).symm
      _ = -(∫ x, ψ x * u x ∂volume) := huw.2.2 v φ
      _ = -(∫ x, ψ x * u' x ∂volume) := congrArg Neg.neg (integral_congr_ae hright)
  exact ⟨transport hf hg, transport hf.symm hg.symm⟩

/-- Weak gradients of the same function agree almost everywhere on the domain. -/
theorem ae_eq_of_has_weak_gradient_on
    (h : has_weak_gradient_on Ω f g) (h' : has_weak_gradient_on Ω f g') :
    g =ᵐ[volume.restrict Ω] g' := by
  have hcoord (i : Fin d) :
      (fun x => (g x) i) =ᵐ[volume.restrict Ω] (fun x => (g' x) i) := by
    let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ i
    have hg : LocallyIntegrableOn (fun x => inner ℝ v (g x)) Ω volume := by
      simpa only [Function.comp_def, innerSL_apply_apply] using
        (innerSL ℝ v).locallyIntegrableOn_comp h.2.1
    have hg' : LocallyIntegrableOn (fun x => inner ℝ v (g' x)) Ω volume := by
      simpa only [Function.comp_def, innerSL_apply_apply] using
        (innerSL ℝ v).locallyIntegrableOn_comp h'.2.1
    have hdist :
        Distribution.ofFun Ω (fun x => inner ℝ v (g x)) volume ⊤ =
        Distribution.ofFun Ω (fun x => inner ℝ v (g' x)) volume ⊤ := by
      apply UniformConvergenceCLM.ext
      intro φ
      rw [Distribution.ofFun_apply hg, Distribution.ofFun_apply hg']
      simp only [smul_eq_mul]
      exact (h.2.2 v φ).trans (h'.2.2 v φ).symm
    have hproj := Distribution.ofFun_injective hg hg' hdist
    simpa only [v, EuclideanSpace.basisFun_inner] using hproj
  have hall : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin d, (g x) i = (g' x) i :=
    ae_all_iff.mpr hcoord
  exact hall.mono (fun _ hx => PiLp.ext hx)

end PaperFormalization.Internal
