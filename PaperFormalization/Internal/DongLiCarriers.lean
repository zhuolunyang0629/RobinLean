module

public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Transparent typing aliases for the Dong–Li statements. -/
@[expose] public section
set_option autoImplicit false
namespace PaperFormalization.Internal

abbrev dongli_E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev dongli_Y (d : ℕ) := WithLp 2 (dongli_E (d - 1) × ℝ)
abbrev dongli_O (d : ℕ) := TopologicalSpace.Opens (dongli_E d)

end PaperFormalization.Internal
end
