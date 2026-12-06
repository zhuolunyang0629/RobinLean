module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Shared Euclidean notation and rigid affine isometries -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace PaperFormalization.Internal

abbrev RigidE (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev RigidO (n : ℕ) := TopologicalSpace.Opens (RigidE n)
noncomputable abbrev RigidSigma {n : ℕ} (W : RigidO n) : Measure (RigidE n) :=
  (Measure.euclideanHausdorffMeasure (n - 1)).restrict (frontier (W : Set (RigidE n)))

noncomputable def rigidPlacementIso {n : ℕ} (R : RigidE n ≃ₗᵢ[ℝ] RigidE n) (a : RigidE n) :
    RigidE n ≃ᵢ RigidE n :=
  R.toIsometryEquiv.trans (IsometryEquiv.vaddConst a)

@[simp] theorem rigidPlacementIso_apply {n : ℕ} (R : RigidE n ≃ₗᵢ[ℝ] RigidE n)
    (a x : RigidE n) : rigidPlacementIso R a x = R x + a := by
  simp [rigidPlacementIso, vadd_eq_add, add_comm]

theorem rigidPlacementIso_volumePreserving {n : ℕ} (R : RigidE n ≃ₗᵢ[ℝ] RigidE n)
    (a : RigidE n) : MeasurePreserving (rigidPlacementIso R a) volume volume := by
  simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
    (rigidPlacementIso R a).measurePreserving_euclideanHausdorffMeasure n

end PaperFormalization.Internal

end
