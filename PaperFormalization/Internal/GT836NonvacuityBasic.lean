module

public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

def gt836_identity_coefficient :
    Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun i j _ => if i = j then 1 else 0

/-- The identity matrix has the required quadratic form on the plane. -/
theorem gt836_identity_quadratic (ξ : EuclideanSpace ℝ (Fin 2)) :
    (Finset.sum Finset.univ (fun i : Fin 2 =>
      Finset.sum Finset.univ (fun j : Fin 2 =>
        gt836_identity_coefficient i j 0 * ξ i * ξ j))) = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [gt836_identity_coefficient, pow_two]

end PaperFormalization.Internal

end
