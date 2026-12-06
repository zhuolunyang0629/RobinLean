module

public import PaperFormalization.Internal.Section2RigidBase

/-! # Rigid transport of volume and normalized surface measures -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators

namespace PaperFormalization.Internal

theorem section2_rigid_measures  : ∀
    (n : ℕ) (R : RigidE n ≃ₗᵢ[ℝ] RigidE n) (a : RigidE n) (W W' : RigidO n),
  (W' : Set (RigidE n)) = (fun x => R x + a) '' (W : Set (RigidE n)) →
  Measure.map (fun x => R x + a) (volume.restrict (W : Set (RigidE n))) =
      volume.restrict (W' : Set (RigidE n)) ∧
  Measure.map (fun x => R x + a) (RigidSigma W) = RigidSigma W' := by
  intro n R a W W' hW
  let e := rigidPlacementIso R a
  let hEmb := e.toHomeomorph.measurableEmbedding
  have hfun : (e : RigidE n → RigidE n) = fun x => R x + a := by
    funext x
    exact rigidPlacementIso_apply R a x
  have hW' : (W' : Set (RigidE n)) = e '' (W : Set (RigidE n)) := by
    calc
      (W' : Set (RigidE n)) = (fun x => R x + a) '' (W : Set (RigidE n)) := hW
      _ = e '' (W : Set (RigidE n)) := by rw [← hfun]
  have hVolumeMap :
      Measure.map (fun x => R x + a) (volume.restrict (W : Set (RigidE n))) =
        volume.restrict ((fun x => R x + a) '' (W : Set (RigidE n))) := by
    calc
      Measure.map (fun x => R x + a) (volume.restrict (W : Set (RigidE n))) =
          Measure.map e (volume.restrict (W : Set (RigidE n))) := by rw [← hfun]
      _ = volume.restrict (e '' (W : Set (RigidE n))) :=
          ((rigidPlacementIso_volumePreserving R a).restrict_image_emb hEmb
            (W : Set (RigidE n))).map_eq
      _ = volume.restrict ((fun x => R x + a) '' (W : Set (RigidE n))) := by rw [hfun]
  have hFrontier : frontier (W' : Set (RigidE n)) = e '' frontier (W : Set (RigidE n)) := by
    calc
      frontier (W' : Set (RigidE n)) = frontier (e '' (W : Set (RigidE n))) := by rw [hW']
      _ = e '' frontier (W : Set (RigidE n)) :=
        (e.toHomeomorph.image_frontier (W : Set (RigidE n))).symm
  constructor
  · calc
      Measure.map (fun x => R x + a) (volume.restrict (W : Set (RigidE n))) =
          volume.restrict ((fun x => R x + a) '' (W : Set (RigidE n))) := hVolumeMap
      _ = volume.restrict (W' : Set (RigidE n)) := by rw [← hW]
  · calc
      Measure.map (fun x => R x + a) (RigidSigma W) =
          (Measure.euclideanHausdorffMeasure (n - 1)).restrict
            (e '' frontier (W : Set (RigidE n))) := by
          calc
            Measure.map (fun x => R x + a) (RigidSigma W) = Measure.map e (RigidSigma W) := by
              rw [← hfun]
            _ = (Measure.euclideanHausdorffMeasure (n - 1)).restrict
                (e '' frontier (W : Set (RigidE n))) := by
              exact ((e.measurePreserving_euclideanHausdorffMeasure (n - 1)).restrict_image_emb
                hEmb (frontier (W : Set (RigidE n)))).map_eq
      _ = RigidSigma W' := by rw [RigidSigma, ← hFrontier]

end PaperFormalization.Internal

end
