module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Clipped tangential datum patch -/

set_option autoImplicit false

@[expose] public section


namespace PaperFormalization.Section3

noncomputable def section3DatumPatch {d : ℕ} (R : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.ball 0 R ∩ Metric.closedBall ξ s

end PaperFormalization.Section3

end
