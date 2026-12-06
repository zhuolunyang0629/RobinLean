module

public import PaperFormalization.Internal.Section2RigidSets
public import PaperFormalization.Internal.Section2RigidMeasures
public import PaperFormalization.Internal.Section2RigidHolder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Restrict


set_option autoImplicit false

public section

open MeasureTheory PaperFormalization
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

theorem section2_representative_transport_back : ∀ (n : ℕ) (β : ℝ≥0)
  (R : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) (a : 𝔼 n) (B D : 𝒪 n),
  (D : Set (𝔼 n)) = (fun x => R x + a) '' (B : Set (𝔼 n)) →
  ∀ (u vB : 𝔼 n → ℝ), ContinuousOn vB (closure (B : Set (𝔼 n))) →
  vB =ᵐ[volume.restrict (B : Set (𝔼 n))] (fun x => u (R x + a)) →
  let vD := fun x => vB (R.symm (x - a))
  ContinuousOn vD (closure (D : Set (𝔼 n))) ∧
  vD =ᵐ[volume.restrict (D : Set (𝔼 n))] u ∧
  Section3.section3HolderSeminorm β (D : Set (𝔼 n)) vD =
    Section3.section3HolderSeminorm β (B : Set (𝔼 n)) vB := by
  intro n β R a B D hD u vB hvB hEq
  dsimp only
  let vD : 𝔼 n → ℝ := fun x => vB (R.symm (x - a))
  let e : 𝔼 n ≃ᵐ 𝔼 n := (rigidPlacementIso R a).toHomeomorph.toMeasurableEquiv
  have he : (e : 𝔼 n → 𝔼 n) = fun x => R x + a := by
    funext x
    simp [e]
  have hDclosure : closure (D : Set (𝔼 n)) = (fun x => R x + a) '' closure (B : Set (𝔼 n)) := by
    rw [hD]
    exact (section2_rigid_sets n R a (B : Set (𝔼 n))).1
  have hvDcont : ContinuousOn vD (closure (D : Set (𝔼 n))) := by
    have hg : Continuous (fun x : 𝔼 n => R.symm (x - a)) :=
      R.symm.continuous.comp (continuous_id.sub continuous_const)
    have hmap : ∀ x ∈ closure (D : Set (𝔼 n)),
        R.symm (x - a) ∈ closure (B : Set (𝔼 n)) := by
      intro x hx
      rw [hDclosure] at hx
      rcases hx with ⟨y, hy, rfl⟩
      simpa using hy
    exact hvB.comp hg.continuousOn hmap
  have hvol := (section2_rigid_measures n R a B D hD).1
  have hmap : Measure.map e (volume.restrict (B : Set (𝔼 n))) =
      volume.restrict (D : Set (𝔼 n)) := by
    rw [he]
    exact hvol
  have hqmp : MeasureTheory.QuasiMeasurePreserving e.symm
      (volume.restrict (D : Set (𝔼 n))) (volume.restrict (B : Set (𝔼 n))) := by
    rw [← hmap]
    exact MeasurableEquiv.quasiMeasurePreserving_symm
      (volume.restrict (B : Set (𝔼 n))) e
  have hEqD := hqmp.ae_eq_comp hEq
  have hesymm (x : 𝔼 n) : e.symm x = R.symm (x - a) := by
    simp [e, rigidPlacementIso]
  have hvDae : vD =ᵐ[volume.restrict (D : Set (𝔼 n))] u := by
    filter_upwards [hEqD] with x hx
    simpa [vD, hesymm] using hx
  have hfun : (fun x : 𝔼 n => vD (R x + a)) = vB := by
    funext x
    simp [vD]
  refine ⟨hvDcont, hvDae, ?_⟩
  have hrigid := (section2_rigid_holder n β R a (B : Set (𝔼 n)) vD).1
  rw [hD, hrigid, hfun]

end PaperFormalization.Internal

end
