module

public import PaperFormalization.Internal.Section2RigidBase

/-! # Rigid transport of closures and frontiers -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

theorem section2_rigid_sets : ∀
    (n : ℕ) (R : RigidE n ≃ₗᵢ[ℝ] RigidE n) (a : RigidE n) (S : Set (RigidE n)),
  closure ((fun x => R x + a) '' S) = (fun x => R x + a) '' closure S ∧
  frontier ((fun x => R x + a) '' S) = (fun x => R x + a) '' frontier S := by
  intro n R a S
  have hfun : (rigidPlacementIso R a : RigidE n → RigidE n) = fun x => R x + a := by
    funext x
    exact rigidPlacementIso_apply R a x
  constructor
  · rw [← hfun]
    exact ((rigidPlacementIso R a).toHomeomorph.image_closure S).symm
  · rw [← hfun]
    exact ((rigidPlacementIso R a).toHomeomorph.image_frontier S).symm

end PaperFormalization.Internal

end
