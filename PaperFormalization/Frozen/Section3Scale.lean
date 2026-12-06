module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt

/-! # Theorem 3.1 local scale -/

set_option autoImplicit false

@[expose] public section


namespace PaperFormalization.Section3

noncomputable def section3Scale {d : ℕ} (ε : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (ε + ‖ξ‖ ^ 2) / 4

end PaperFormalization.Section3

end
