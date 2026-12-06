module

public import PaperFormalization.Frozen.H1Membership
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure

/-!
# Translating weak gradients and H¹ representatives

Translation preserves the literal weak-gradient identity on the translated
open domain. Translating both the function and its given weak gradient also
preserves H¹ membership. These are gradient-transport ingredients for later
density arguments.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev

namespace PaperFormalization.Internal

/-- Translating a function and its weak gradient preserves the weak-gradient
relation on the literal preimage of the original open domain. -/
theorem has_weak_gradient_on_comp_add_right
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfg : has_weak_gradient_on Ω f g)
    (a : EuclideanSpace ℝ (Fin d)) :
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
      ⟨{x | x + a ∈ Ω}, Ω.isOpen.preimage (continuous_id.add_const a)⟩
    has_weak_gradient_on U (fun x ↦ f (x + a)) (fun x ↦ g (x + a)) := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨{x | x + a ∈ Ω}, Ω.isOpen.preimage (continuous_id.add_const a)⟩
  have hT : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x + a)
      volume volume := measurePreserving_add_right volume a
  have hT_emb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin d) ↦ x + a) :=
    (MeasurableEquiv.addRight a).measurableEmbedding
  have hlocal {V : Type} [NormedAddCommGroup V]
      (u : EuclideanSpace ℝ (Fin d) → V)
      (hu : LocallyIntegrableOn u (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) :
      LocallyIntegrableOn (fun x ↦ u (x + a))
        (U : Set (EuclideanSpace ℝ (Fin d))) volume := by
    apply (locallyIntegrableOn_iff U.isOpen.isLocallyClosed).mpr
    intro K hKU hK
    have hTK : (fun x : EuclideanSpace ℝ (Fin d) ↦ x + a) '' K ⊆
        (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      rintro z ⟨w, hw, rfl⟩
      exact hKU hw
    have huK : IntegrableOn u
        ((fun x : EuclideanSpace ℝ (Fin d) ↦ x + a) '' K) volume :=
      hu.integrableOn_compact_subset hTK (hK.image (continuous_id.add_const a))
    exact (hT.integrableOn_image hT_emb).mp huK
  change has_weak_gradient_on U (fun x ↦ f (x + a)) (fun x ↦ g (x + a))
  refine ⟨hlocal f hfg.1, hlocal g hfg.2.1, ?_⟩
  intro v φ
  have hsupport : tsupport (fun z : EuclideanSpace ℝ (Fin d) ↦ φ (z - a)) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    intro z hz
    have hzφ : z - a ∈ tsupport φ :=
      (tsupport_comp_subset_preimage (fun w ↦ φ w) (continuous_id.sub continuous_const)) hz
    have hzU := φ.tsupport_subset hzφ
    change (z - a) + a ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) at hzU
    simpa only [sub_add_cancel] using hzU
  let ψ : TestFunction Ω ℝ ⊤ :=
    ⟨fun z ↦ φ (z - a), φ.contDiff.comp (contDiff_id.sub contDiff_const),
      φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight a), hsupport⟩
  have hψ_apply (z : EuclideanSpace ℝ (Fin d)) : ψ z = φ (z - a) := rfl
  have hψ_coe : (ψ : EuclideanSpace ℝ (Fin d) → ℝ) = (fun z ↦ φ (z - a)) := rfl
  have hψ_deriv (z : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ v ψ : TestFunction Ω ℝ ⊤) z =
        (TestFunction.lineDerivCLM ℝ v φ : TestFunction U ℝ ⊤) (z - a) := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le ψ le_top,
      TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ le_top, hψ_coe, fderiv_comp_sub a]
  have hleft :
      (∫ z, φ z * inner ℝ v (g (z + a)) ∂volume) =
        ∫ z, ψ z * inner ℝ v (g z) ∂volume := by
    simpa only [hψ_apply, add_sub_cancel_right] using
      integral_add_right_eq_self (fun z ↦ ψ z * inner ℝ v (g z)) a
  have hright :
      (∫ z, (TestFunction.lineDerivCLM ℝ v φ : TestFunction U ℝ ⊤) z *
        f (z + a) ∂volume) =
        ∫ z, (TestFunction.lineDerivCLM ℝ v ψ : TestFunction Ω ℝ ⊤) z * f z ∂volume := by
    simpa only [hψ_deriv, add_sub_cancel_right] using
      integral_add_right_eq_self
        (fun z ↦ (TestFunction.lineDerivCLM ℝ v ψ : TestFunction Ω ℝ ⊤) z * f z) a
  rw [hleft, hright]
  exact hfg.2.2 v ψ

end PaperFormalization.Internal

end
